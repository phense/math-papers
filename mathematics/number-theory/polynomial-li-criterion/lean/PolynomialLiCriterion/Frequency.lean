-- SPDX-License-Identifier: CC-BY-4.0
module

public import PolynomialLiCriterion.Recurrence
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Counting returns in the sampling variable

The interval (a,a+N] contains at least ⌊N/B⌋ hits, with a single B for every a.
Density uses the actual liminf of the proportions for a = 0.
-/

public section
noncomputable section
namespace PolynomialLi
open Filter Polynomial Topology Finset

/-- Count roots in (a,a+N], without counting the polynomial values themselves. -/
@[expose] def hits (A : ℕ → Prop) (a N : ℕ) : ℕ := by
  classical
  exact ((Ioc a (a+N)).filter A).card

/-- Lower natural density of a predicate on the positive integers. -/
@[expose] def lowerDensity (A : ℕ → Prop) : ℝ :=
  liminf (fun N : ℕ ↦ (hits A 0 N : ℝ) / N) atTop

theorem BoundedGaps.mono_eventually {A B : ℕ → Prop} (h : BoundedGaps A)
    (he : ∀ᶠ k in atTop, A k → B k) : BoundedGaps B := by
  obtain ⟨L,hL⟩ := h
  obtain ⟨K,hK⟩ := eventually_atTop.1 he
  refine ⟨K+L, fun m ↦ ?_⟩
  obtain ⟨k,hk,hk',ha⟩ := hL (m+K)
  exact ⟨k,by omega,by omega,hK k (by omega) ha⟩

theorem BoundedGaps.frequently {A : ℕ → Prop} (h : BoundedGaps A) :
    ∃ᶠ k in atTop, A k := by
  obtain ⟨L,hL⟩ := h
  exact frequently_atTop.2 fun m ↦ by
    obtain ⟨k,hk,_,ha⟩ := hL m
    exact ⟨k,hk,ha⟩

/-- Choose one hit in each of the disjoint complete blocks. -/
theorem BoundedGaps.blocks {A : ℕ → Prop} (h : BoundedGaps A) :
    ∃ B : ℕ, 0 < B ∧ ∀ a N, N / B ≤ hits A a N := by
  classical
  obtain ⟨L,hL⟩ := h
  let B := L+1
  have hb : 0 < B := Nat.succ_pos _
  refine ⟨B,hb,fun a N ↦ ?_⟩
  choose f hlo hhi hf using fun j : ℕ ↦ hL (a + j * B + 1)
  have upper (j : ℕ) : f j ≤ a + (j+1) * B := by
    rw [Nat.succ_mul]
    have := hhi j
    dsimp [B] at *
    omega
  have hm : StrictMono f := by
    refine strictMono_nat_of_lt_succ fun j ↦ ?_
    exact lt_of_le_of_lt (upper j) (hlo (j+1))
  unfold hits
  rw [← card_range (N / B)]
  refine card_le_card_of_injOn f ?_ hm.injective.injOn
  intro j hj
  have hj' := Nat.succ_le_of_lt (mem_range.mp hj)
  have hmul := (Nat.mul_le_mul_right B hj').trans (Nat.div_mul_le_self N B)
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by have := hlo j; omega,
    (upper j).trans (Nat.add_le_add_left hmul _)⟩,hf j⟩

/-- The same block length B gives lower density at least 1/B. -/
theorem density_of_blocks {A : ℕ → Prop} {B : ℕ} (hB : 0 < B)
    (hcount : ∀ a N, N / B ≤ hits A a N) : 1 / (B : ℝ) ≤ lowerDensity A := by
  classical
  have hb : (0 : ℝ) < B := by exact_mod_cast hB
  have ht : Tendsto (fun n : ℕ ↦ 1 / (B : ℝ) - 1 / n) atTop (𝓝 (1 / (B : ℝ))) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := 1 / (B : ℝ))).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
  unfold lowerDensity
  refine le_liminf_of_le ?_ ?_
  · apply IsBoundedUnder.isCoboundedUnder_ge
    refine isBoundedUnder_of_eventually_le (a := 1) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hc : hits A 0 n ≤ n := by
      unfold hits
      exact (card_filter_le _ _).trans (by simp)
    exact (div_le_iff₀ (by exact_mod_cast hn : (0 : ℝ) < n)).2 (by simpa using hc)
  · filter_upwards [eventually_gt_atTop 0, ht.eventually_const_lt hx] with n hn h
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hrem := Nat.mod_lt n hB
    have he := Nat.mod_add_div n B
    have hm := Nat.mul_le_mul_left B (hcount 0 n)
    have hq : (n : ℝ) ≤ (B : ℝ) + B * hits A 0 n := by
      exact_mod_cast (by omega : n ≤ B + B * hits A 0 n)
    refine h.le.trans ?_
    field_simp
    linarith

theorem BoundedGaps.positive {A : ℕ → Prop} (h : BoundedGaps A) : 0 < lowerDensity A := by
  obtain ⟨B,hB,hcount⟩ := h.blocks
  exact lt_of_lt_of_le (by positivity) (density_of_blocks hB hcount)

/-- No independence or finite-order assumptions. The product topology even allows
an arbitrary index type if the target is a fixed neighborhood. -/
theorem simultaneous_returns {ι : Type*} (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    (P : ℤ[X]) (h0 : P.eval 0 = 0) {U : Set (ι → ℂ)} (hU : U ∈ 𝓝 1) :
    BoundedGaps (fun k : ℕ ↦ (fun i ↦ z i ^ P.eval (k : ℤ)) ∈ U) := by
  let v : ι → Circle := fun i ↦ ⟨z i, mem_sphere_zero_iff_norm.mpr (hz i)⟩
  let F : (ι → Circle) → (ι → ℂ) := fun x i ↦ ↑(x i)
  have hc : Continuous F :=
    continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)
  have ht : Tendsto F (𝓝 (v ^ P.eval 0)) (𝓝 1) := by
    rw [h0, zpow_zero]
    exact hc.continuousAt
  have h := polynomial_returns v P (U := F ⁻¹' U) (ht hU)
  exact h

/-- The density is in k, not in n = k². -/
theorem square_recurrence {ι : Type*} (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    {U : Set (ι → ℂ)} (hU : U ∈ 𝓝 1) :
    0 < lowerDensity (fun k : ℕ ↦ (fun i ↦ z i ^ (k^2)) ∈ U) := by
  have h := (simultaneous_returns z hz (X^2) (by simp) hU).positive
  simpa only [eval_pow, eval_X, ← Nat.cast_pow, zpow_natCast] using h

end PolynomialLi
