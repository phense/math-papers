-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Scale
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Integrating the complementary estimate

A test need only be continuous on the closed interval. In particular its two endpoint
values are independent.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open MeasureTheory Set Filter Topology
open scoped Asymptotics

def mass (N : ℕ) (g : ℝ → ℝ) (s : Set ℝ) :=
  (∫ x in s, g x * Rat.fareyDiscrepancy N x ^ 4) / (N : ℝ) ^ 3

theorem mass_scaled (N : ℕ) (g : ℝ → ℝ) (s : Set ℝ) :
    mass N g s = (N : ℝ) * ∫ x in s, g x * U N x ^ 4 := by
  rw [mass, ← integral_div, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rcases Nat.eq_zero_or_pos N with rfl | hn
  · simp
  · unfold U
    field_simp

theorem test_bound {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    ∃ B : ℝ, 0 < B ∧ ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ B := by
  obtain ⟨B,hB,he⟩ := (isCompact_Icc.image_of_continuousOn hg).isBounded.exists_pos_norm_le
  exact ⟨B,hB,fun x hx ↦ by simpa only [Real.norm_eq_abs] using he (g x) (mem_image_of_mem g hx)⟩

theorem disc_integrable (N p : ℕ) :
    IntegrableOn (fun x ↦ Rat.fareyDiscrepancy N x ^ p) (Icc 0 1) := by
  have hh : IntegrableOn (fun _ : ℝ ↦ (2 * (Rat.fareyCard N : ℝ)) ^ p) (Icc 0 1) :=
    integrableOn_const (by simp)
  refine hh.mono' ((SecondMoment.measurable_fareyDiscrepancy N).pow_const p).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Icc ?_)
  intro x hx
  rw [Real.norm_eq_abs, abs_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine (SecondMoment.abs_fareyDiscrepancy_le N x).trans ?_
  rw [abs_of_nonneg hx.1]
  nlinarith [mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) (Rat.fareyCard N)) hx.2]

theorem test_integrable (N : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    IntegrableOn (fun x ↦ g x * Rat.fareyDiscrepancy N x ^ 4) (Icc 0 1) := by
  obtain ⟨B,_,hb⟩ := test_bound hg
  exact (disc_integrable N 4).bdd_mul (hg.aestronglyMeasurable measurableSet_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ by
      simpa only [Real.norm_eq_abs] using hb x hx)

theorem weighted_integrable (N : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    IntegrableOn (fun x ↦ g x * U N x ^ 4) (Icc 0 1) := by
  simp only [U, div_pow, ← mul_div_assoc]
  exact (test_integrable N hg).div_const _

private theorem Control.minor_mass_le (b : Control) {N : ℕ} (hN : 1 ≤ N)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ B)
    {s : Set ℝ} (hs : MeasurableSet s) (hsub : s ⊆ Icc 0 1)
    (ha : ∀ x ∈ s, Away N (H N) x) :
    |mass N g s| ≤ B * (17 * b.C * (N : ℝ) ^ (59 / 60 : ℝ)) ^ 2 *
      SecondMoment.fareyContL2 N / (N : ℝ) ^ 3 := by
  let c := B * (17 * b.C * (N : ℝ) ^ (59 / 60 : ℝ)) ^ 2
  have hc : 0 ≤ c := by unfold c; positivity
  rw [mass, abs_div, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)^3)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have he : SecondMoment.fareyContL2 N = ∫ x in Icc (0 : ℝ) 1, Rat.fareyDiscrepancy N x ^ 2 := by
    rw [SecondMoment.fareyContL2, intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  rw [he]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ x in s, c * Rat.fareyDiscrepancy N x ^ 2 := by
      refine setIntegral_mono_on ((test_integrable N hg).mono_set hsub).abs
        (((disc_integrable N 2).mono_set hsub).const_mul c) hs ?_
      intro x hx
      rw [abs_mul, abs_pow, show (4 : ℕ) = 2+2 by decide, pow_add, ← mul_assoc]
      simp only [sq_abs]
      have hm := b.minor_bound hN (hsub hx) (ha x hx)
      have hd : Rat.fareyDiscrepancy N x ^ 2 ≤ (17*b.C*(N : ℝ)^(59/60 : ℝ))^2 :=
        (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hm 2)
      unfold c
      gcongr
      exact hb x (hsub hx)
    _ = c * ∫ x in s, Rat.fareyDiscrepancy N x ^ 2 := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (setIntegral_mono_set (disc_integrable N 2) (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall hsub)) hc

/-- The order-dependent set may be any measurable part of the complementary region. -/
theorem minor_integral_of_rh (rh : RiemannHypothesis)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {E : ℕ → Set ℝ}
    (hE : ∀ᶠ N in atTop, MeasurableSet (E N) ∧ E N ⊆ Icc 0 1 ∧
      ∀ x ∈ E N, Away N (H N) x) :
    Tendsto (fun N ↦ mass N g (E N)) atTop (𝓝 0) := by
  obtain ⟨b⟩ := control_of_rh rh
  obtain ⟨B,hB,hb⟩ := test_bound hg
  obtain ⟨K,hK⟩ := Asymptotics.isBigO_iff.mp
    (SecondMoment.fareyContL2_isBigO_of_rh rh (show (0 : ℝ) < 1 / 60 by norm_num))
  have ht : Tendsto (fun N : ℕ ↦ B * (17 * b.C)^2 * K * (N : ℝ)^(-(1/60 : ℝ)))
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/60)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (B * (17*b.C)^2 * K)
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_ ht
  filter_upwards [hE,hK,eventually_ge_atTop 1] with N he hk hn
  have hp : (0 : ℝ) < N := by exact_mod_cast hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp.le _)] at hk
  refine (b.minor_mass_le hn hg hB.le hb he.1 he.2.1 he.2.2).trans ?_
  calc
    _ ≤ B * (17 * b.C * (N : ℝ) ^ (59/60 : ℝ)) ^ 2 * (K * (N : ℝ) ^ (1+1/60 : ℝ)) /
        (N : ℝ) ^ 3 := by
          gcongr; exact (le_abs_self _).trans hk
    _ = B * (17 * b.C)^2 * K * (((N : ℝ) ^ (59/60 : ℝ)) ^ 2 *
        (N : ℝ) ^ (1+1/60 : ℝ) / (N : ℝ)^3) := by ring
    _ = _ := by
      rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp,
        ← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_sub hp]
      norm_num

end FareyFourthMoment
