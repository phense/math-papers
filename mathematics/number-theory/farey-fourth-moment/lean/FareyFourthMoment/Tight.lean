-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Head
import Mathlib.Tactic

/-!
# Complementary mass under fourth-power summability

The order of choices matters. Make the tail small first. Then let N grow
with the first cut fixed.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter Topology MeasureTheory FareyFourthMoment.Dyadic
open scoped ArithmeticFunction.Moebius

theorem Envelope.head_fourth (b : Envelope) {N : ℕ} (hN : 1 ≤ N) (J : ℕ)
    {s : Set ℝ} (hsub : s ⊆ Set.Icc 0 1) {R : ℝ}
    (hu : ∀ᵐ x ∂volume.restrict s, |cut N (2^J) x| ≤ (N : ℝ) * R) :
    (∫ x in s, cut N (2^J) x ^ 4) / (N : ℝ)^3 ≤ R ^ 2 * (3 * (b.r J * scale J ^ 3)^2) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hi := cut_integrable N (2^J) 2
  rw [div_le_iff₀ (by positivity : 0 < (N : ℝ)^3)]
  calc
    _ ≤ ∫ x in s, ((N : ℝ) * R)^2 * cut N (2^J) x ^ 2 := by
      refine integral_mono_ae ((cut_integrable N (2^J) 4).mono_set hsub)
        ((hi.mono_set hsub).const_mul _) ?_
      filter_upwards [hu] with x hx
      have he := pow_le_pow_left₀ (abs_nonneg _) hx 2
      rw [sq_abs] at he
      exact (show cut N (2^J) x ^ 4 = cut N (2^J) x ^ 2 * cut N (2^J) x ^ 2 by ring).le.trans
        (mul_le_mul_of_nonneg_right he (sq_nonneg _))
    _ ≤ _ := by
      rw [integral_const_mul]
      have he := (setIntegral_mono_set hi (Eventually.of_forall fun x ↦ sq_nonneg _)
        (Eventually.of_forall hsub)).trans (b.head_L2 N J)
      exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq (by ring)

def Envelope.globalBound (b : Envelope) : ℝ :=
  64 * (3 * (b.r 0 * scale 0 ^ 3)^2 + b.error 0 + 1)

theorem Envelope.global_bound (b : Envelope) {N : ℕ} (hN : 1 ≤ N) :
    mass N (fun _ ↦ 1) (Set.Icc 0 1) ≤ b.globalBound := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hu : ∀ᵐ x ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      |cut N (2^0) x| ≤ (N : ℝ) * 1 := by
    refine Eventually.of_forall fun x ↦ ?_
    simpa [cut] using (rotation_abs N x).trans (show (N : ℝ)/2 ≤ N by linarith)
  have he := b.head_fourth hN 0 (Set.Subset.refl _) hu
  rw [one_pow,one_mul] at he
  refine (b.mass_bound hN 0 measurableSet_Icc (Set.Subset.refl _)).trans ?_
  unfold Envelope.globalBound
  have hv : 1 / (N : ℝ)^3 ≤ 1 := one_div_le_one_div_of_le zero_lt_one
    (one_le_pow₀ hn) |>.trans_eq (one_div_one)
  gcongr

theorem Envelope.rest_estimate (b : Envelope) {N : ℕ} (hN : 1 ≤ N) (J : ℕ) :
    mass N (fun _ ↦ 1) (rest N) ≤
      64 * (((2:ℝ)^J * 4)^2 * (3 * (b.r J * scale J ^ 3)^2) * (1 / H N ^ 2) +
        b.error J + 1 / (N : ℝ)^3) := by
  have hu : ∀ᵐ x ∂volume.restrict (rest N),
      |cut N (2^J) x| ≤ (N : ℝ) * ((2:ℝ)^J * 4 / H N) := by
    filter_upwards [head_sup hN (2^J)] with x hx
    refine hx.trans_eq ?_
    push_cast
    ring
  have he := b.head_fourth hN J Set.sdiff_subset hu
  refine (b.mass_bound hN J (measurable_rest N) Set.sdiff_subset).trans ?_
  rw [show ((2:ℝ)^J * 4)^2 * (3 * (b.r J * scale J ^ 3)^2) * (1 / H N ^ 2) =
    ((2:ℝ)^J * 4 / H N)^2 * (3 * (b.r J * scale J ^ 3)^2) by ring]
  gcongr
  exact he

theorem mass_one_nonneg (N : ℕ) (s : Set ℝ) : 0 ≤ mass N (fun _ ↦ 1) s :=
  div_nonneg (integral_nonneg fun _ ↦ by positivity) (by positivity)

theorem Envelope.rest_limit (b : Envelope) :
    Tendsto (fun N ↦ mass N (fun _ ↦ 1) (rest N)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun N ↦
    ha.trans_le (mass_one_nonneg _ _), ?_⟩
  intro ε hε
  have ht := b.error_limit.const_mul 64
  rw [mul_zero] at ht
  obtain ⟨J,hJ⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  have hv : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)^3) atTop (𝓝 0) := by
    simp only [one_div]
    exact ((tendsto_pow_atTop (by decide : (3 : ℕ) ≠ 0)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
  have he := ((((H_inverse_power 2 (by decide)).const_mul
    (((2:ℝ)^J * 4)^2 * (3 * (b.r J * scale J ^ 3)^2))).add_const (b.error J)).add hv).const_mul 64
  rw [mul_zero, zero_add, add_zero] at he
  filter_upwards [eventually_ge_atTop 1,he.eventually (gt_mem_nhds hJ)] with N hN h
  exact (b.rest_estimate hN J).trans_lt h

theorem rest_test_of_zero
    (h : Tendsto (fun N ↦ mass N (fun _ ↦ 1) (rest N)) atTop (𝓝 0)) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1)) :
    Tendsto (fun N ↦ mass N g (rest N)) atTop (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := test_bound hg
  have he := h.const_mul B
  rw [mul_zero] at he
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) (Eventually.of_forall ?_) he
  intro N
  change |mass N g (rest N)| ≤ B * mass N (fun _ ↦ 1) (rest N)
  simp only [mass,one_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)^3),
    ← mul_div_assoc, ← integral_const_mul]
  refine div_le_div_of_nonneg_right (abs_integral_le_integral_abs.trans ?_) (by positivity)
  refine setIntegral_mono_on ((test_integrable N hg).mono_set Set.sdiff_subset).abs
    (((disc_integrable N 4).mono_set Set.sdiff_subset).const_mul B) (measurable_rest N) ?_
  intro x hx
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Rat.fareyDiscrepancy N x ^ 4)]
  exact mul_le_mul_of_nonneg_right (hb _ hx.1) (by positivity)

theorem Envelope.rest_test (b : Envelope) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1)) :
    Tendsto (fun N ↦ mass N g (rest N)) atTop (𝓝 0) :=
  rest_test_of_zero b.rest_limit hg

end FareyFourthMoment
