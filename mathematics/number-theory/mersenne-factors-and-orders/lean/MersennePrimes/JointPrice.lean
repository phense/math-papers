module

public import MersennePrimes.JointScreened
public import MersennePrimes.JointModel
import Mathlib.Tactic

/-! A uniform count at one screened index greater than two. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem jointScreened_large (hw : WeightedUpper) (hh : PrimeHarmonicEstimate)
    (hd : JointDensity) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, ∀ m : ℕ, 2 < m → (m:ℝ) ≤ jointDepth x →
      ((jointScreened m x).card:ℝ) ≤ L*(x/(log x)^2)*((jointRatio m)^2/(m:ℝ)^2) := by
  obtain ⟨f,F,M,C,hf,hl,hC,he⟩ := hd
  obtain ⟨A,hA,hp⟩ := jointDepth_product hh
  obtain ⟨K,hK,hs⟩ := jointSift_bound hw hh
  refine ⟨K*(4*|M| * A+C),by positivity,?_⟩
  filter_upwards [hp,jointDepth_error,eventually_ge_atTop 2,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with x hu hc hx hv
  intro m hm hz
  have hm₀ : 0 < m := by omega
  have hx₁ : 1 < x := by linarith
  have hx₀ := zero_lt_one.trans hx₁
  have hv₀ := log_pos hx₁
  obtain ⟨t,j,h⟩ := radicalChoice_exists hm₀
  apply (mul_le_mul_iff_left₀ hv₀).mp
  refine (jointScreened_weight h.2.2.1 hf hl hx).trans ?_
  refine (hs h hm hf he hC hx hz (jointDepth_range hx₁.le).2.2).trans ?_
  have h₁ := jointSift_main h hm₀ hx₁ M hu
  have h₂ := jointSift_error hm₀ hx₁ hv hz hc
  rw [mul_assoc C]
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ hK.le)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hC.le) hK.le)).trans_eq
      (by field_simp)

end MersennePrimes
