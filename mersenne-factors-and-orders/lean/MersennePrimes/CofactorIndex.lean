module

public import MersennePrimes.PrimitiveLayers
import Mathlib.Tactic

/-! Every prime dividing the order cofactor gives a splitting test, even when it divides the order. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

@[expose] def cofactorIndex (p q : ℕ) := (q-1)/p

theorem cofactorIndex_eq {p q : ℕ} (hp : p.Prime)
    (h : q ∈ (mersenne p).primeFactors) :
    0 < cofactorIndex p q ∧ p < q ∧ p * cofactorIndex p q + 1 = q := by
  have hh : q ∈ primitiveLayer p := by rwa [primitiveLayer_prime hp]
  have he := (mem_filter.mp hh).2
  obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp h
  have : Fact q.Prime := ⟨hq⟩
  have ho := (mersenne_odd.mpr hp.ne_zero).of_dvd_nat hd
  have hn : (2 : ZMod q) ≠ 0 := by
    have hu : ((2:ℕ) : ZMod q) ≠ 0 := mt (ZMod.natCast_eq_zero_iff 2 q).mp
      (hq.coprime_iff_not_dvd.mp ho.coprime_two_right)
    simpa using hu
  have hf : p ∣ q-1 := he ▸ ZMod.orderOf_dvd_card_sub_one hn
  have h1 := hq.one_lt
  have h2 := Nat.le_of_dvd (show 0 < q-1 by omega) hf
  unfold cofactorIndex
  exact ⟨Nat.div_pos h2 hp.pos,by omega,by rw [Nat.mul_div_cancel' hf];omega⟩

theorem cofactorIndex_split {p q l : ℕ} (hp : p.Prime)
    (h : q ∈ (mersenne p).primeFactors) (hd : l ∣ cofactorIndex p q) :
    splitTest l q := by
  have hh : q ∈ primitiveLayer p := by rwa [primitiveLayer_prime hp]
  have he := (mem_filter.mp hh).2
  have hu : q-1 = p * cofactorIndex p q := by
    have := (cofactorIndex_eq hp h).2.2
    omega
  rw [splitTest,hu]
  refine ⟨dvd_mul_of_dvd_right hd _,orderOf_dvd_iff_pow_eq_one.mp ?_⟩
  rw [he,Nat.mul_div_assoc _ hd]
  exact dvd_mul_right _ _

end MersennePrimes
