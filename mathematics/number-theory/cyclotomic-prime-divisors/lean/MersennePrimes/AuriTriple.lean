module

public import MersennePrimes.AuriSupport
public import MersennePrimes.AuriInjective
import Mathlib.Tactic

/-! A third distinct prime divisor at an index congruent to four modulo eight. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

theorem auri_three_factors {n q b N : ℕ} (hn : Odd n) (hn' : 1 < n) (hs : Squarefree n)
    (ht : n+4 ≤ (4*n).totient) (hr : auriRough b n) (hb : 3 ≤ b)
    (hl : 8*(n+2) < 2^b) (hq : q.Prime) (h8 : q ≡ 5 [MOD 8]) (h3 : q ≡ 2 [MOD 3])
    (hd : q ∣ Nat.cyclotomicEval (4*n) 2) (hu : q < 2^b)
    (hc : n.Prime → n%8 ≠ 1 → n+2 ≤ N) (he : q ∉ fivePowerLoss b N) :
    3 ≤ (Nat.cyclotomicEval (4*n) 2).primeFactors.card := by
  refine three_primes_of_no_powers (auriPart_gt (by decide : (1:ℤ)^2 = 1) hn ht)
    (auriPart_gt (by decide : (-1:ℤ)^2 = 1) hn ht) (auriPart_coprime (by decide) hn)
    (auriPart_mul (by decide) hn) hq hd ?_
    (fun _ hj ↦ auriPart_negative_exclusion hn hr hl hq h8 hj)
  intro j hj h
  have hr' : auriRough 3 n := fun p hp h' ↦ (Nat.mul_le_mul_left 2 hb).trans (hr p hp h')
  obtain ⟨ho,hp,hne,_⟩ := auriPart_positive_exception hn hn' hs hr' h8 h3 h
  have hcut := (auriPart_power_size (by decide : (1:ℤ)^2 = 1) hn hq h).trans (hc hp hne)
  have heq := auriPart_five hp hn (hr _ hp dvd_rfl)
  rw [h,Nat.cast_pow] at heq
  exact he (mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨hj,hcut⟩,mem_filter.mpr ⟨mem_range.mpr hu,ho,heq⟩⟩)

end MersennePrimes
