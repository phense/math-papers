module

public import MersennePrimes.JointHits
public import MersennePrimes.JointLevel
import Mathlib.Tactic

/-! Add all errors up to the sieve level before selecting the power cutoff. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

theorem jointHits_total {m t j : ℕ} (h : radicalChoice m t j) (hm : 2 < m)
    {f : ℝ → ℝ} {F M C x z : ℝ} (hf : jointBump f F) (he : JointEnvelope f M C) (hC : 0 < C)
    (hx : 2 ≤ x) (hz : (m:ℝ) ≤ z) (hu : z^11 ≤ √(3*x)) :
    ∑ D ∈ choiceLevel (jointScreen m z) (z^10),
      |weightedHits (Nat.primesLE ⌊3*x⌋₊) (jointWeight m (t*j) f x) (∏ p ∈ D, p) -
        jointMain x M m t/((∏ p ∈ D, p).totient:ℝ)| ≤ C*x^(1-jointLoss)*z^22 := by
  let T := choiceLevel (jointScreen m z) (z^10)
  have hz₀ := (Nat.cast_nonneg m).trans hz
  have hx₀ : 0 < x := by linarith
  have hp (p : ℕ) (h : p ∈ jointScreen m z) := ((mem_jointScreen hz₀).mp h).1
  calc
    _ ≤ ∑ _D ∈ T, C*x^(1-jointLoss)*z^12 := by
      refine sum_le_sum fun D hD ↦ ?_
      obtain ⟨hd,hc,hv⟩ := jointScreen_level hz₀ hD
      obtain ⟨hn,ht⟩ := jointLevel_degree h (by omega) hz hv
      exact (jointHits_error h hm hd hc hf he hx (hn.trans hu)).trans
        (mul_le_mul_of_nonneg_left ht (by positivity))
    _ ≤ z^10 * (C*x^(1-jointLoss)*z^12) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (choiceLevel_card hp (by positivity)) (by positivity)
    _ = _ := by ring

theorem jointSift_bound (hi : WeightedUpper) (hh : PrimeHarmonicEstimate) :
    ∃ K : ℝ, 0 < K ∧ ∀ {m t j : ℕ}, radicalChoice m t j → 2 < m →
      ∀ {f : ℝ → ℝ} {F M C x z : ℝ}, jointBump f F → JointEnvelope f M C → 0 < C →
      2 ≤ x → (m:ℝ) ≤ z → z^11 ≤ √(3*x) →
      weightedSift (Nat.primesLE ⌊3*x⌋₊) (jointScreen m z) (jointWeight m (t*j) f x) ≤
        K*(jointMain x M m t*((∏ p ∈ Nat.primesLE ⌊z⌋₊, (1-1/(p:ℝ)))*jointRatio m)) +
        K*(C*x^(1-jointLoss)*z^22) := by
  obtain ⟨K,hK,hs⟩ := jointLocal_sieve hi hh
  refine ⟨K,hK,?_⟩
  intro m t j h hm f F M C x z hf he hC hx hz hu
  have hz₂ : 2 ≤ z := (by exact_mod_cast hm.le : (2:ℝ) ≤ m).trans hz
  have hz₀ := (Nat.cast_nonneg m).trans hz
  have hb : 0 ≤ jointMain x M m t := le_max_right _ _
  have hp (p : ℕ) (h : p ∈ jointScreen m z) := (mem_jointScreen hz₀).mp h
  have hh' := hs _ _ (jointWeight_nonneg m (t*j) hf hx) z hz₂ (jointScreen m z)
    (fun p h ↦ ⟨(hp p h).1,(hp p h).2.1,(hp p h).2.2.1⟩) _ hb
  exact hh'.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (jointScreen_product (by omega : 0 < m) z) hb) hK.le)
    (mul_le_mul_of_nonneg_left (jointHits_total h hm hf he hC hx hz hu) hK.le))

end MersennePrimes
