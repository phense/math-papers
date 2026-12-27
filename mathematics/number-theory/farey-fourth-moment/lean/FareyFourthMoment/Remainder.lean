-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Bands
public import FareyFourthMoment.MinorIntegral
import Mathlib.Tactic

/-!
# A uniform fourth-moment estimate for the discarded Möbius terms
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open MeasureTheory Filter Topology FareyFourthMoment.Dyadic

def remainder (N J : ℕ) (x : ℝ) := cut N (2^(J+N)) x - cut N (2^J) x

theorem full_cut {N B : ℕ} (hn : 1 ≤ N) (hb : N ≤ B)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Rat.fareyDiscrepancy N x + 1/2 = -cut N B x := by
  rw [SecondMoment.bernoulli1_expansion hn hx.1 hx.2, cut_swap]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [min_eq_right ((Nat.div_le_self N k).trans hb)]; rfl

theorem remainder_eq {N : ℕ} (hn : 1 ≤ N) (J : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Rat.fareyDiscrepancy N x = -(cut N (2^J) x + remainder N J x + 1/2) := by
  have he : N ≤ 2^(J+N) := N.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  unfold remainder
  linarith [full_cut hn he hx]

theorem remainder_bands (N J : ℕ) (x : ℝ) :
    remainder N J x = ∑ j ∈ Finset.Ico J (J+N), band N j x := by
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  simpa only [band, remainder, Nat.add_assoc, Nat.add_zero] using
    (Finset.sum_range_sub (fun k ↦ cut N (2^(J+k)) x) N).symm

theorem remainder_integrable (N J p : ℕ) :
    IntegrableOn (fun x ↦ remainder N J x ^ p) (Set.Icc (0 : ℝ) 1) := by
  let c (k : ℕ) := coeff N (2^(J+N)) k - coeff N (2^J) k
  have he : remainder N J = signal N c := by
    funext x
    simp only [remainder, cut_signal, signal, ← Finset.sum_sub_distrib, c, sub_mul]
  rw [he]
  exact signal_integrable _ _ _

def Envelope.error (b : Envelope) (J : ℕ) :=
  192 * A^4 * ∑' k : ℕ, b.r (k+J) ^ 4

theorem Envelope.error_nonneg (b : Envelope) (J : ℕ) : 0 ≤ b.error J :=
  mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)

theorem Envelope.error_limit (b : Envelope) : Tendsto b.error atTop (𝓝 0) := by
  unfold Envelope.error
  simpa only [mul_zero] using
    (tendsto_sum_nat_add (fun j ↦ b.r j ^ 4)).const_mul (192 * A^4)

theorem Envelope.remainder_fourth (b : Envelope) (N J : ℕ) :
    (∫ x in Set.Icc (0 : ℝ) 1, remainder N J x ^ 4) ≤ b.error J * (N : ℝ)^3 := by
  simp_rw [remainder_bands]
  refine (b.bands_fourth _ _).trans ?_
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Envelope.error, mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := (summable_nat_add_iff (f := fun j ↦ b.r j ^ 4) J).mpr b.summable
  simpa only [Nat.add_comm J] using he.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)

lemma two_fourth (u v : ℝ) : (u+v)^4 ≤ 8 * (u^4+v^4) := by
  have he : (u+v)^2 ≤ 2 * (u^2+v^2) := by nlinarith [sq_nonneg (u-v)]
  nlinarith [pow_le_pow_left₀ (sq_nonneg (u+v)) he 2, sq_nonneg (u^2-v^2)]

theorem Envelope.mass_bound (b : Envelope) {N : ℕ} (hn : 1 ≤ N) (J : ℕ)
    {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ Set.Icc 0 1) :
    mass N (fun _ ↦ 1) s ≤ 64 * (((∫ x in s, cut N (2^J) x ^ 4) / (N : ℝ)^3) +
      b.error J + 1 / (N : ℝ)^3) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hn
  have hi := (cut_integrable N (2^J) 4).mono_set hsub
  have hr := remainder_integrable N J 4
  have hu : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc 0 1) := integrableOn_const (by simp)
  have ha : IntegrableOn (fun x ↦ remainder N J x ^ 4 + 1) (Set.Icc (0 : ℝ) 1) := hr.add hu
  have hv : (∫ x in s, remainder N J x ^ 4 + 1) ≤ b.error J * (N : ℝ)^3 + 1 := by
    refine (setIntegral_mono_set ha (Eventually.of_forall fun x ↦
      add_nonneg (by positivity : 0 ≤ remainder N J x ^ 4) zero_le_one) (Eventually.of_forall hsub)).trans ?_
    rw [integral_add hr hu, setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
    simpa using b.remainder_fourth N J
  simp only [mass,one_mul]
  rw [div_le_iff₀ (by positivity : 0 < (N : ℝ)^3)]
  calc
    _ ≤ ∫ x in s, 64 * (cut N (2^J) x ^ 4 + (remainder N J x ^ 4 + 1)) := by
      refine setIntegral_mono_on ((disc_integrable N 4).mono_set hsub)
        ((hi.add (ha.mono_set hsub)).const_mul _) hs fun x hx ↦ ?_
      rw [remainder_eq hn J (hsub hx)]
      nlinarith [two_fourth (cut N (2^J) x) (remainder N J x),
        two_fourth (cut N (2^J) x + remainder N J x) (1/2)]
    _ ≤ 64 * ((∫ x in s, cut N (2^J) x ^ 4) + (b.error J * (N : ℝ)^3 + 1)) := by
      rw [integral_const_mul, integral_add hi (ha.mono_set hsub)]
      gcongr
    _ = _ := by field_simp; ring

end FareyFourthMoment
