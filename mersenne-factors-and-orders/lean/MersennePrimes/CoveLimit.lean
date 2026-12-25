module

public import MersennePrimes.CoveDensity
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic

/-! Transferring the positive gain to a strict Mertens-scale density bound. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

@[expose] def coveRate (B : ℕ) := ((covePeriod B).card:ℝ)/B.factorial

@[expose] def CoveMertens : Prop :=
  Tendsto (fun B : ℕ ↦ ((B.factorial.totient:ℝ)/B.factorial)*log B)
    atTop (𝓝 (exp (-eulerMascheroniConstant)))

theorem coveLimit (hs : CovePowerShare) (hm : CoveMertens) :
    ∃ c : ℝ, exp (-eulerMascheroniConstant) < c ∧
      ∀ᶠ B : ℕ in atTop, c < coveRate B * log B := by
  obtain ⟨η,hη,hh⟩ := coveDensity_gain hs
  have he : exp (-eulerMascheroniConstant) < exp (-eulerMascheroniConstant)*(1+η) := by
    nlinarith [exp_pos (-eulerMascheroniConstant)]
  obtain ⟨c,hl,hu⟩ := exists_between he
  refine ⟨c,hl,?_⟩
  have hf := (hm.mul_const (1+η)).eventually (lt_mem_nhds hu)
  filter_upwards [hh,hf,eventually_ge_atTop 1] with B hb ht h1
  have hp := Nat.factorial_pos B
  have hg := log_nonneg (show (1:ℝ) ≤ B by exact_mod_cast h1)
  apply lt_of_lt_of_le ht
  change (B.factorial.totient:ℝ)/B.factorial*log B*(1+η) ≤ _
  rw [mul_right_comm,div_mul_eq_mul_div,coveRate]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb (by positivity)) hg

end MersennePrimes
