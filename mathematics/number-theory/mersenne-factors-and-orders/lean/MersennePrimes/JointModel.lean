module

public import MersennePrimes.JointRemainder
public import MersennePrimes.JointDepth
import Mathlib.Tactic

/-! The main term and the full cost at fixed index with the same totient correction. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

theorem jointMain_bound {m t j : ℕ} (h : radicalChoice m t j) (hm : 0 < m)
    {x : ℝ} (hx : 0 ≤ x) (M : ℝ) :
    jointMain x M m t ≤ 4*|M| * x*jointRatio m/(m:ℝ)^2 := by
  have ht := h.1
  have hv := Nat.totient_pos.mpr hm
  have hp := zero_lt_one.trans_le (jointRatio_pos hm)
  have hc : (m:ℝ)/t ≤ 4 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast h.2.1)
  refine max_le ?_ (by positivity)
  calc
    _ ≤ x*|M|/((m.totient:ℝ)*t) := by gcongr; exact le_abs_self _
    _ = (m:ℝ)/t*((m:ℝ)/m.totient)*(x*|M|/(m:ℝ)^2) := by field_simp
    _ ≤ 4*jointRatio m*(x*|M|/(m:ℝ)^2) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul hc (jointRatio_lower hm).2
        (by positivity) (by norm_num)) (by positivity)
    _ = _ := by ring

theorem jointSift_main {m t j : ℕ} (h : radicalChoice m t j) (hm : 0 < m)
    {x A : ℝ} (hx : 1 < x) (M : ℝ)
    (hu : ∏ p ∈ Nat.primesLE ⌊jointDepth x⌋₊, (1-1/(p:ℝ)) ≤ A/log x) :
    jointMain x M m t*((∏ p ∈ Nat.primesLE ⌊jointDepth x⌋₊, (1-1/(p:ℝ)))*jointRatio m) ≤
      4*|M| * A*(x/log x)*((jointRatio m)^2/(m:ℝ)^2) := by
  have hp := zero_lt_one.trans_le (jointRatio_pos hm)
  have hx₀ := zero_lt_one.trans hx
  have hv : 0 ≤ ∏ p ∈ Nat.primesLE ⌊jointDepth x⌋₊, (1-1/(p:ℝ)) := by
    refine prod_nonneg fun p h ↦ ?_
    have hl := Nat.prime_of_mem_primesLE h
    rw [sub_nonneg,div_le_one (by exact_mod_cast hl.pos : 0 < (p:ℝ))]
    exact_mod_cast hl.one_le
  refine (mul_le_mul (jointMain_bound h hm hx₀.le M)
    (mul_le_mul_of_nonneg_right hu hp.le) (by positivity) (by positivity)).trans_eq ?_
  ring

theorem jointSift_error {m : ℕ} (hm : 0 < m) {x : ℝ}
    (hx : 1 < x) (hl : 1 ≤ log x) (hz : (m:ℝ) ≤ jointDepth x)
    (hu : x^(1-jointLoss)*(jointDepth x)^24 ≤ x/(log x)^2) :
    x^(1-jointLoss)*(jointDepth x)^22 ≤ x/log x*((jointRatio m)^2/(m:ℝ)^2) := by
  have hx₀ := zero_lt_one.trans hx
  have hl₀ := log_pos hx
  have hz₀ := (Nat.cast_nonneg m).trans hz
  have hr := jointRatio_pos hm
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_assoc]
  calc
    _ ≤ x^(1-jointLoss)*((jointDepth x)^22*(jointDepth x)^2) := by gcongr
    _ = x^(1-jointLoss)*(jointDepth x)^24 := by ring
    _ ≤ x/(log x)^2 := hu
    _ ≤ x/log x := div_le_div_of_nonneg_left hx₀.le hl₀ (by nlinarith)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hr)

end MersennePrimes
