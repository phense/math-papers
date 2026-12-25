module

public import MersennePrimes.DivisorCapacity
import Mathlib.Tactic

/-! A constant-sensitive count of possible small prime divisors at the quadratic scale. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem primeWidth_shift :
    Tendsto (fun x : ℝ ↦ x/(x-1)) atTop (𝓝 1) := by
  have hh : Tendsto (fun x : ℝ ↦ 1/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have he := hh.const_sub 1
  rw [sub_zero] at he
  have hu := he.inv₀ one_ne_zero
  rw [inv_one] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h : (1:ℝ)-1/x = (x-1)/x := by rw [sub_div,div_self hx.ne']
  rw [h,inv_div]

theorem primeWidth_limit {c : ℝ} (hc : 0 < c) (A : ℝ) :
    Tendsto (fun x : ℝ ↦ (4*A*(x/(x-1))*(primeWidth c x/log (primeWidth c x))) *
      log x / x) atTop (𝓝 (A*c/2)) := by
  have he := (((primeWidth_shift.const_mul (4*A)).mul (primeWidth_ratio c)).mul
    (primeWidth_log hc))
  rw [show 4*A*1*(c/8)*1 = A*c/2 by ring] at he
  refine he.congr fun x ↦ ?_
  ring

theorem cappedFactors_quadratic {c C : ℝ} (hc : 0 < c) (hC : c < C) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      ((cappedFactors p (c*(p:ℝ)^2)).card:ℝ) * log p < C*p := by
  let A := 1+C/c
  have ha : 2 < A := by have := (one_lt_div hc).mpr hC; unfold A; linarith
  have hu : A*c/2 < C := by unfold A; rw [add_mul,div_mul_cancel₀ _ hc.ne']; linarith
  obtain ⟨B,_,hh⟩ := cappedFactors_uniform ha
  have hl := (primeWidth_limit hc A).eventually (gt_mem_nhds hu)
  have he := (primeWidth_atTop hc).eventually (eventually_ge_atTop B)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hl,
    tendsto_natCast_atTop_atTop.eventually he,eventually_gt_atTop 2] with p hl he hp h
  have hp0 : 0 < (p:ℝ) := by positivity
  have hy : c*(p:ℝ)^2/(8*p)+1 = primeWidth c p := by
    unfold primeWidth
    field_simp
  have hb := hh p h (h.odd_of_ne_two hp.ne') (c*(p:ℝ)^2) (by rw [hy]; exact he)
  rw [hy] at hb
  have ht := log_pos (show (1:ℝ) < p by exact_mod_cast h.one_lt)
  exact (mul_le_mul_of_nonneg_right hb ht.le).trans_lt ((div_lt_iff₀ hp0).mp hl)

end MersennePrimes
