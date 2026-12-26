module

public import MersennePrimes.JointTotient
public import MersennePrimes.WeightedUpper
import Mathlib.Tactic

/-! The multiplicative local densities for the extra divisibility test. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

@[expose] def jointLocal (p : ℕ) := 1/((p:ℝ)-1)

theorem jointLocal_bounds {p : ℕ} (hp : 3 ≤ p) :
    (0 ≤ jointLocal p ∧ jointLocal p ≤ 1-1/3) ∧
      1/(p:ℝ) ≤ jointLocal p ∧ jointLocal p ≤ 2*(1/(p:ℝ)) := by
  have hh : (3:ℝ) ≤ p := by exact_mod_cast hp
  have ha : (0:ℝ) < p-1 := by linarith
  have hb : (0:ℝ) < p := by linarith
  unfold jointLocal
  rw [div_le_iff₀ ha,div_le_div_iff₀ hb ha,mul_one_div,div_le_div_iff₀ ha hb]
  exact ⟨⟨by positivity,by linarith⟩,by linarith,by linarith⟩

theorem jointLocal_prod {D : Finset ℕ} (hp : ∀ p ∈ D, p.Prime) :
    ∏ p ∈ D, jointLocal p = 1/((∏ p ∈ D, p).totient:ℝ) := by
  rw [jointTotient_squarefree hp]
  simp only [jointLocal,prod_div_distrib,prod_const_one]

theorem jointLocal_sieve (hi : WeightedUpper) (hh : PrimeHarmonicEstimate) :
    ∃ K : ℝ, 0 < K ∧ ∀ (A : Finset ℕ) (w : ℕ → ℝ), (∀ q ∈ A, 0 ≤ w q) →
      ∀ z : ℝ, 2 ≤ z → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ (p:ℝ) ≤ z) →
      ∀ X : ℝ, 0 ≤ X →
      weightedSift A P w ≤ K*(X*∏ p ∈ P, (1-1/(p:ℝ))) +
        K*∑ D ∈ choiceLevel P (z^10),
          |weightedHits A w (∏ p ∈ D, p) - X/((∏ p ∈ D, p).totient:ℝ)| := by
  obtain ⟨C,hC⟩ := primeHarmonic_block hh
  obtain ⟨K,hK,h⟩ := hi (2*C)
  refine ⟨K,hK,?_⟩
  intro A w hw z hz P hp X hX
  have hb (p : ℕ) (h : p ∈ P) := jointLocal_bounds (hp p h).2.1
  have he := h A w hw z hz P (fun p h ↦ ⟨(hp p h).1,(hp p h).2.2⟩)
    X jointLocal hX (fun p h ↦ (hb p h).1) (by
      intro v hv
      let S := P.filter (fun p : ℕ ↦ v < (p:ℝ) ∧ (p:ℝ) ≤ v^2)
      have hd := hC v hv S (fun p h ↦ ⟨(hp p (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hd zero_le_two)
      rw [mul_sum]
      exact sum_le_sum fun p h ↦ (hb p (mem_filter.mp h).1).2.2)
  refine he.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ hX) hK.le) (le_of_eq ?_))
  · exact prod_le_prod₀ (fun p h ↦ sub_nonneg.mpr ((hb p h).1.2.trans (by norm_num)))
      (fun p h ↦ sub_le_sub_left (hb p h).2.1 _)
  · refine congrArg (fun y : ℝ ↦ K*y) (sum_congr rfl fun D hD ↦ ?_)
    have hd := mem_powerset.mp (mem_filter.mp hD).1
    rw [jointLocal_prod (fun p h ↦ (hp p (hd h)).1),mul_one_div]

end MersennePrimes
