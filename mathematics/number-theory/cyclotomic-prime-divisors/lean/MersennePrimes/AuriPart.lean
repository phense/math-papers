module

public import MersennePrimes.AuriCyclotomic
public import MersennePrimes.AuriDivisibility
import Mathlib.Tactic

/-! The signed cyclotomic parts recover the original factors by divisor products. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

@[expose] def auriPart (σ : ℤ) (n : ℕ) := (Nat.cyclotomicEval (4*n) 2).gcd (auri σ n)

theorem auriPart_mul {σ : ℤ} (hs : σ^2 = 1) {n : ℕ} (hn : Odd n) :
    auriPart σ n * auriPart (-σ) n = Nat.cyclotomicEval (4*n) 2 := by
  apply (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime (auri_coprime hs hn)).mpr
  rw [auri_mul hs hn]
  exact four_cyclotomic_dvd hn

theorem auriPart_coprime {σ : ℤ} (hs : σ^2 = 1) {n : ℕ} (hn : Odd n) :
    (auriPart σ n).Coprime (auriPart (-σ) n) :=
  ((auri_coprime hs hn).of_dvd_left (Nat.gcd_dvd_right _ _)).of_dvd_right
    (Nat.gcd_dvd_right _ _)

theorem auriPart_dvd {σ : ℤ} (hs : σ^2 = 1) {m n : ℕ} (hn : Odd n) (hd : m ∣ n) :
    auriPart σ m ∣ auri σ n :=
  (Nat.gcd_dvd_right _ _).trans (auri_divisibility hs hn hd)

theorem auriPart_prod {σ : ℤ} (hs : σ^2 = 1) {n : ℕ} (hn : Odd n) :
    ∏ d ∈ n.divisors, auriPart σ d = auri σ n := by
  have hs' : (-σ)^2 = 1 := by simpa using hs
  have he : (∏ d ∈ n.divisors, auriPart σ d) * (∏ d ∈ n.divisors, auriPart (-σ) d) =
      auri σ n * auri (-σ) n := by
    rw [← prod_mul_distrib,auri_mul hs hn,← four_cyclotomic_prod hn]
    exact prod_congr rfl fun d hd ↦ auriPart_mul hs (hn.of_dvd_nat (Nat.dvd_of_mem_divisors hd))
  apply Nat.dvd_antisymm
  · have hc : (∏ d ∈ n.divisors, auriPart σ d).Coprime (auri (-σ) n) :=
      Nat.coprime_prod_left_iff.mpr fun d hd ↦
        (auri_coprime hs hn).of_dvd_left (auriPart_dvd hs hn (Nat.dvd_of_mem_divisors hd))
    exact hc.dvd_of_dvd_mul_right ⟨_,he.symm⟩
  have hc : (auri σ n).Coprime (∏ d ∈ n.divisors, auriPart (-σ) d) :=
    Nat.coprime_prod_right_iff.mpr fun d hd ↦
      (auri_coprime hs hn).of_dvd_right (auriPart_dvd hs' hn (Nat.dvd_of_mem_divisors hd))
  exact hc.dvd_of_dvd_mul_right ⟨_,he⟩

end MersennePrimes
