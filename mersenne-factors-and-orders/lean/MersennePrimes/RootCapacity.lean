module

public import MersennePrimes.DivisorDeficit
import Mathlib.Tactic

/-! Simultaneous control of the density of admissible divisors above the lower endpoint. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology MeasureTheory

@[expose] def rootLower (u x : ℝ) := 8*x*x^u

theorem rootLower_sieve {A u : ℝ} (hA : 2 < A) (hu : 0 < u) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ t : ℝ, rootLower u p ≤ t →
      ((cappedFactors p t).card:ℝ) ≤
        (4*A*((p:ℝ)/(p-1))*((1+1/(p:ℝ)^u)/(8*u)))/((p:ℝ)*log p)*t := by
  obtain ⟨B,hB,h⟩ := cappedFactors_uniform hA
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop hu).eventually (eventually_ge_atTop B)),
    eventually_gt_atTop 2] with p hb hp hpr t ht
  have hp0 : 0 < (p:ℝ) := by positivity
  have hp1 : (1:ℝ) < p := by exact_mod_cast hpr.one_lt
  have hl := log_pos hp1
  have hy : (p:ℝ)^u ≤ t/(8*p) := by
    rw [le_div_iff₀' (by positivity)]
    exact ht
  have hb' : B ≤ t/(8*p)+1 := by linarith
  have hh := h p hpr (hpr.odd_of_ne_two hp.ne') t hb'
  have hu' : u*log p ≤ log (t/(8*p)+1) := by
    rw [← log_rpow hp0]
    exact log_le_log (by positivity) (by linarith)
  have he : t/(8*p)+1 ≤ (1+1/(p:ℝ)^u)*(t/(8*p)) := by
    rw [add_mul,one_mul,one_div,inv_mul_eq_div]
    exact add_le_add_right ((one_le_div (by positivity)).mpr hy) _
  have hx : 0 < (p:ℝ)-1 := sub_pos.mpr hp1
  have ha : 0 < A := by linarith
  refine hh.trans ?_
  calc
    _ ≤ 4*A*((p:ℝ)/(p-1))*((t/(8*p)+1)/(u*log p)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by linarith) (by positivity)
        hu') (by positivity)
    _ ≤ 4*A*((p:ℝ)/(p-1))*((1+1/(p:ℝ)^u)*(t/(8*p))/(u*log p)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he (by positivity)) (by positivity)
    _ = _ := by ring

theorem rootLower_uniform {u D : ℝ} (hu : 0 < u) (hd : 1 < u*D) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ∀ t : ℝ, rootLower u p ≤ t →
      ((cappedFactors p t).card:ℝ) ≤ D/((p:ℝ)*log p)*t := by
  let A := 1+u*D
  have hA : 2 < A := by unfold A; linarith
  have ha : 4*A*1*((1+0)/(8*u)) < D := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    unfold A
    linarith
  have ht : Tendsto (fun x : ℝ ↦ 1/x^u) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hu)
  have hh := ((primeWidth_shift.const_mul (4*A)).mul
    ((ht.const_add 1).div_const (8*u))).eventually (gt_mem_nhds ha)
  filter_upwards [rootLower_sieve hA hu,tendsto_natCast_atTop_atTop.eventually hh]
    with p he h hp t ht
  have hp0 := hp.pos
  have hl := log_pos (show (1:ℝ)<p by exact_mod_cast hp.one_lt)
  have ht0 : 0 ≤ t := le_trans (by unfold rootLower; positivity) ht
  exact (he hp t ht).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (le_of_lt h) (by positivity)) ht0)

end MersennePrimes
