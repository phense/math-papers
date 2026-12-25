module

public import MersennePrimes.ResidueBox
import Mathlib.Tactic

/-! An upper bound in terms of omitted prime mass and the sum of prime progression errors. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset ArithmeticFunction

theorem residue_product {S : Finset ℕ} (hs : ∀ q ∈ S, q.Prime ∧ 3 ≤ q) :
    ∏ q ∈ S, (1 - residueWeight q) ≤ exp (-(∑ q ∈ S, 1/(q:ℝ))) := by
  rw [← sum_neg_distrib,exp_sum]
  apply prod_le_prod₀
  · intro q hq
    have hh : (3:ℝ) ≤ q := by exact_mod_cast (hs q hq).2
    rw [residueWeight_prime (hs q hq).1]
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith)).mpr (by linarith))
  · intro q hq
    have hh : (3:ℝ) ≤ q := by exact_mod_cast (hs q hq).2
    rw [residueWeight_prime (hs q hq).1]
    apply le_trans _ (Real.add_one_le_exp _)
    linarith [one_div_le_one_div_of_le (by linarith : 0 < (q:ℝ)-1)
      (by linarith : (q:ℝ)-1 ≤ q)]

theorem residue_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ {X Y : ℝ}, 2 ≤ X → 2 ≤ Y →
      ∀ {S : Finset ℕ}, (∀ q ∈ S, q.Prime ∧ 3 ≤ q ∧ (q:ℝ) ≤ Y) →
      ∀ {a : ℕ}, a.Coprime (∏ q ∈ S, q) →
        ((avoidClass X S a).card:ℝ) ≤ C * TauCeti.Real.logIntegral X *
          exp (-(∑ q ∈ S, 1/(q:ℝ))) + ∑ d ∈ Icc 1 ⌊Y⌋₊, maxPiModError X d := by
  have ht := residue_dimension (P := 1) (by simp)
  obtain ⟨C,hC,h⟩ := Finset.exists_abs_siftedSum_sub_le_rpow (ι := ℕ) ht.1 ht.2.1
  refine ⟨C+1,by positivity,fun {X Y} hx hy {S} hs {a} ha ↦ ?_⟩
  let P := ∏ q ∈ S, q
  have he : P.primeFactors = S := Nat.primeFactors_prod fun q hq ↦ (hs q hq).1
  have hsq : Squarefree P := by simpa only [he] using Nat.squarefree_prod_primeFactors P
  have hg := residue_dimension (P := P) (by rw [he]; exact fun q hq ↦ (hs q hq).2.1)
  have hl := TauCeti.Real.logIntegral_nonneg hx
  have h' := h (Nat.primesLE ⌊X⌋₊) P hsq (fun _ ↦ 1) (fun p ↦ ((a:ℤ)-(p:ℕ)).natAbs)
    residueWeight (fun _ _ ↦ zero_le_one) _ _ hl hy hg
    (by rw [he]; exact fun q hq ↦ (hs q hq).2.2) 1 le_rfl
  rw [he,Real.one_rpow,Real.rpow_one, mul_one] at h'
  rw [residue_sifted X a (fun q hq ↦ (hs q hq).1)] at h'
  have hu := (le_abs_self _).trans h'
  refine le_trans (b := (C+1)*TauCeti.Real.logIntegral X * (∏ q ∈ S, (1-residueWeight q)) +
    ∑ d ∈ P.divisors with ((d:ℕ):ℝ) ≤ Y, maxPiModError X d) ?_ (add_le_add ?_ ?_)
  · have hh := sum_le_sum (s := P.divisors.filter fun d ↦ ((d:ℕ):ℝ) ≤ Y)
      fun d hd ↦ residue_remainder hx ha (mem_filter.mp hd).1
    linarith only [hu,hh]
  · exact mul_le_mul_of_nonneg_left (residue_product fun q hq ↦
      ⟨(hs q hq).1,(hs q hq).2.1⟩) (by positivity)
  · apply sum_le_sum_of_subset_of_nonneg _ (fun d _ _ ↦ maxPiModError_nonneg X d)
    intro d hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp hd).1,
      Nat.le_floor (mem_filter.mp hd).2⟩

end MersennePrimes
