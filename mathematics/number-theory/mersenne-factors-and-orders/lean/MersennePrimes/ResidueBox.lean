module

public import MersennePrimes.ResidueDimension
public import PaperLib.NumberTheory.ArithmeticFunction.ProgressionPrimeCount
public import PaperLib.NumberTheory.Sieve.FundamentalLemma
import Mathlib.Tactic

/-! Translate divisibility of a difference to prime counts in reduced residue classes. -/

public section
noncomputable section
namespace MersennePrimes
open Finset ArithmeticFunction

open scoped Classical

@[expose] def avoidClass (X : ℝ) (S : Finset ℕ) (a : ℕ) : Finset ℕ :=
  (Nat.primesLE ⌊X⌋₊).filter fun p ↦ ∀ q ∈ S, ¬p ≡ a [MOD q]

theorem residue_dvd (p a d : ℕ) : d ∣ ((a:ℤ)-p).natAbs ↔ p ≡ a [MOD d] := by
  rw [Nat.modEq_iff_dvd,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]

theorem residue_progression (X : ℝ) (a d : ℕ) :
    (∑ p ∈ Nat.primesLE ⌊X⌋₊ with d ∣ ((a:ℤ)-(p:ℕ)).natAbs, (1:ℝ)) =
    (Nat.primeCountingMod X d a : ℝ) := by
  rw [sum_const,nsmul_eq_mul,mul_one,Nat.primeCountingMod_def]
  apply congrArg Nat.cast
  apply congrArg Finset.card
  ext p
  simp only [mem_filter,Nat.mem_primesLE,mem_Icc,residue_dvd,Int.natCast_modEq_iff]
  exact ⟨fun ⟨⟨hl,hp⟩,he⟩ ↦ ⟨⟨hp.pos,hl⟩,hp,he⟩,fun ⟨⟨_,hl⟩,hp,he⟩ ↦ ⟨⟨hl,hp⟩,he⟩⟩

theorem residue_sifted (X : ℝ) (a : ℕ) {S : Finset ℕ} (hs : ∀ q ∈ S, Nat.Prime q) :
    (Nat.primesLE ⌊X⌋₊).siftedSum (fun _ ↦ 1)
      (fun p ↦ ((a:ℤ)-p).natAbs.gcd (∏ q ∈ S, q)) = ((avoidClass X S a).card:ℝ) := by
  rw [siftedSum,sum_const,nsmul_eq_mul,mul_one]
  apply congrArg Nat.cast
  apply congrArg Finset.card
  ext p
  rw [avoidClass,mem_filter,mem_filter,← Nat.coprime_iff_gcd_eq_one,Nat.coprime_prod_right_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun q ↦ forall_congr' fun hq ↦
    Nat.coprime_comm.trans ((hs q hq).coprime_iff_not_dvd.trans (not_congr (residue_dvd _ _ _)))

theorem residue_remainder {X : ℝ} (hx : 2 ≤ X) {a P : ℕ} (ha : a.Coprime P)
    {d : ℕ} (hd : d ∈ P.divisors) :
    |(∑ p ∈ Nat.primesLE ⌊X⌋₊ with d ∣ ((a:ℤ)-(p:ℕ)).natAbs, (1:ℝ)) -
      residueWeight d * TauCeti.Real.logIntegral X| ≤ maxPiModError X d := by
  have hc : IsCoprime (a:ℤ) (d:ℤ) := by
    rw [Int.isCoprime_iff_nat_coprime,Int.natAbs_natCast,Int.natAbs_natCast]
    exact ha.of_dvd_right (Nat.mem_divisors.mp hd).1
  rw [residue_progression,residueWeight,div_mul_eq_mul_div,one_mul]
  exact abs_primeCountingMod_sub_logIntegral_le_maxPiModError hx le_rfl
    (Nat.pos_of_mem_divisors hd) hc

end MersennePrimes
