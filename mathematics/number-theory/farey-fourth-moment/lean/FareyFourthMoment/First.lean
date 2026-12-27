-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Fourier
public import FareyFourthMoment.Weak
import Mathlib.Tactic

/-!
# Consequences of bounded normalized fourth moments

The first Fourier coefficient controls Mertens at the critical exponent.
Together with the estimate at zero this supplies both inputs to localization.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter MeasureTheory Topology Set PaperLib.ArithmeticFunction

def firstMass (N : ℕ) (s : Set ℝ) : ℝ :=
  (∫ x in s, |Rat.fareyDiscrepancy N x|) / (N : ℝ)^(3/4 : ℝ)

theorem first_integrable (N : ℕ) :
    IntegrableOn (fun x ↦ |Rat.fareyDiscrepancy N x|) (Icc 0 1) := by
  simpa only [IntegrableOn, pow_one] using (disc_integrable N 1).abs

theorem first_nonneg (N : ℕ) (s : Set ℝ) : 0 ≤ firstMass N s :=
  div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)

theorem first_fourier {N : ℕ} (hN : 1 ≤ N) :
    |mertens (N : ℝ)| / (N : ℝ)^(3/4 : ℝ) ≤ 2 * Real.pi * firstMass N (Icc 0 1) := by
  have he := SecondMoment.abs_mertens_le_two_pi_mul_fareyContL1 hN
  rw [SecondMoment.fareyContL1,intervalIntegral.integral_of_le zero_le_one] at he
  rw [firstMass,integral_Icc_eq_integral_Ioc,← mul_div_assoc]
  exact div_le_div_of_nonneg_right he (by positivity)

private theorem small_or_fourth {z η : ℝ} (hz : 0 ≤ z) (hp : 0 < η) :
    z ≤ η + z^4/η^3 := by
  rcases le_total z η with h | h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  · refine (le_div_iff₀ (by positivity : 0 < η^3)).mpr ?_ |>.trans
      (le_add_of_nonneg_left hp.le)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h 3) hz).trans_eq (by ring)

theorem first_bound (N : ℕ) {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ Icc 0 1)
    {η : ℝ} (hp : 0 < η) :
    firstMass N s ≤ η + mass N (fun _ ↦ 1) s / η^3 := by
  have hv : volume.real s ≤ 1 := by
    refine (measureReal_mono hsub (by simp)).trans ?_
    simp [Real.volume_real_Icc]
  have hi : IntegrableOn (fun _ : ℝ ↦ η) s :=
    (integrableOn_const (by simp : volume (Icc (0 : ℝ) 1) ≠ ⊤)).mono_set hsub
  have hj := (((disc_integrable N 4).mono_set hsub).div_const ((N : ℝ)^3)).div_const (η^3)
  rw [firstMass, ← integral_div]
  refine (setIntegral_mono_on (((first_integrable N).mono_set hsub).div_const _)
    (hi.add hj) hs ?_).trans ?_
  · intro x _
    have he := small_or_fourth (show 0 ≤ |Rat.fareyDiscrepancy N x| /
      (N : ℝ)^(3/4 : ℝ) by positivity) hp
    rw [div_pow, ← abs_pow, abs_of_nonneg (fourth_nonneg _),
      ← Real.rpow_mul_natCast (Nat.cast_nonneg _),
      show (3/4 : ℝ) * (4 : ℕ) = (↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at he
    exact he
  · simp only [Pi.add_apply]
    rw [integral_add hi hj, setIntegral_const, smul_eq_mul, integral_div, integral_div]
    simp only [mass,one_mul]
    exact add_le_add_left (mul_le_of_le_one_left hp.le hv) _

/-- Bounded fourth mass at the scale N³ gives an ordinary exponent 3/4. -/
theorem quarter_of_bounded {K : ℝ}
    (hK : ∀ᶠ N in atTop, mass N (fun _ ↦ 1) (Icc 0 1) ≤ K) : Nonempty Quarter := by
  obtain ⟨n₀,h₀⟩ := eventually_atTop.1 hK
  let L : ℝ := ∑ n ∈ Finset.range n₀, |mertens (n : ℝ)|
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let C := 1 + L + 2 * Real.pi * (1 + |K|)
  have hp : 0 ≤ 2 * Real.pi * (1 + |K|) := by positivity
  have hc : 1 ≤ C := by dsimp [C]; linarith
  refine ⟨⟨C,hc,fun n ↦ ?_⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, mertens_zero, abs_zero]
    exact mul_nonneg (zero_le_one.trans hc) (by positivity)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases lt_or_ge n n₀ with he | he
  · have hm : |mertens (n : ℝ)| ≤ L := Finset.single_le_sum
      (f := fun m : ℕ ↦ |mertens (m : ℝ)|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr he)
    exact hm.trans ((show L ≤ C by dsimp [C]; linarith).trans
      (le_mul_of_one_le_right (zero_le_one.trans hc) (Real.one_le_rpow hn' (by norm_num))))
  · rw [← div_le_iff₀ (by positivity : 0 < (n : ℝ)^(3/4 : ℝ))]
    refine (first_fourier hn).trans ?_
    have hb := first_bound n measurableSet_Icc (Subset.refl _) zero_lt_one
    rw [one_pow, div_one] at hb
    exact (mul_le_mul_of_nonneg_left (hb.trans (add_le_add_right ((h₀ n he).trans (le_abs_self K)) _))
      (by positivity : 0 ≤ 2 * Real.pi)).trans (by dsimp [C]; linarith)

theorem localization_of_bounded {K : ℝ}
    (hK : ∀ᶠ N in atTop, mass N (fun _ ↦ 1) (Icc 0 1) ≤ K) : Nonempty Localization := by
  obtain ⟨b⟩ := quarter_of_bounded hK
  exact ⟨b.localization (profile_integrable_of_bounded hK)⟩

end FareyFourthMoment
