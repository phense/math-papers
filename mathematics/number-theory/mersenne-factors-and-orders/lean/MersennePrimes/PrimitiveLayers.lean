module

public import MersennePrimes.OrderSeries
public import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Tactic

/-! Group the prime divisors by their first Mersenne index. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

@[expose] def primitiveLayer (n : ℕ) :=
  (mersenne n).primeFactors.filter (fun q ↦ orderOf (2 : ZMod q) = n)

theorem primitiveLayer_disjoint (t : Finset ℕ) :
    (↑t : Set ℕ).PairwiseDisjoint primitiveLayer := by
  intro m _ n _ h
  exact disjoint_left.mpr fun _ hm hn ↦ h ((mem_filter.mp hm).2.symm.trans (mem_filter.mp hn).2)

theorem primitiveLayer_prime {p : ℕ} (hp : p.Prime) :
    primitiveLayer p = (mersenne p).primeFactors := by
  refine filter_true_of_mem fun q hq ↦ ?_
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < q) := ⟨(Nat.prime_of_mem_primeFactors hq).one_lt⟩
  have hz := (ZMod.natCast_eq_zero_iff (mersenne p) q).mpr (Nat.dvd_of_mem_primeFactors hq)
  have he := congrArg (fun n : ℕ ↦ (n : ZMod q)) (succ_mersenne p)
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,hz,zero_add] at he
  exact orderOf_eq_prime he.symm (by
    intro h
    have h1 : (1 : ZMod q) = 0 := by linear_combination h
    exact one_ne_zero h1)

@[expose] def layerCost (b s : ℝ) (n : ℕ) :=
  (∑ q ∈ primitiveLayer n, (log q)^b/q)*s^n.primeFactors.card

theorem layerCost_as_sum (b s : ℝ) (n : ℕ) :
    layerCost b s n = ∑ q ∈ primitiveLayer n, primeOrderCost b s q := by
  rw [layerCost,sum_mul]
  refine sum_congr rfl fun q hq ↦ ?_
  obtain ⟨hq,he⟩ := mem_filter.mp hq
  rw [primeOrderCost,ite_eq_left (Nat.prime_of_mem_primeFactors hq),orderDiscount,he]

theorem layerCost_summable {b s : ℝ} (hs : 0 ≤ s) (h : Summable (primeOrderCost b s)) :
    Summable (layerCost b s) := by
  refine summable_of_sum_le (c := ∑' q, primeOrderCost b s q) ?_ ?_
  · intro n
    rw [Pi.zero_apply,layerCost_as_sum]
    exact sum_nonneg fun q _ ↦ primeOrderCost_nonneg hs b q
  · intro t
    simp_rw [layerCost_as_sum]
    rw [← sum_biUnion (primitiveLayer_disjoint t)]
    exact h.sum_le_tsum _ (fun q _ ↦ primeOrderCost_nonneg hs b q)

end MersennePrimes
