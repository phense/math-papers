module

public import MersennePrimes.AuriDivisor
public import MersennePrimes.AuriOrder
import Mathlib.Tactic

/-! Force the first occurrence of a selected prime beyond the square root. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem five_gap_order {η δ X : ℝ} (hx : 16 ≤ X) (h4 : 4 ≤ X^(δ/2)) {q : ℕ}
    (h : q ∈ fiveGap η δ X) :
    X^(1/2+δ) < oddQuarterOrder q ∧ (oddQuarterOrder q:ℝ) < X ∧
    1 < oddQuarterOrder q ∧ Odd (oddQuarterOrder q) ∧ oddQuarterOrder q ∣ q/4 ∧
    oddQuarterOrder q ∈ roughParts η X ∧
    (4*oddQuarterOrder q).Coprime (mersenne (4*oddQuarterOrder q)) ∧
    Nat.IsZsigmondyPrime 2 (4*oddQuarterOrder q) q := by
  have hx0 : 0 < X := by linarith
  have hx8 : 8 ≤ X := by linarith
  have hc := five_gap_clean h
  obtain ⟨hp,hl,_,h8,_,_,_,hn,hu,_⟩ := five_quarter hx8 (mem_filter.mp hc).1
  obtain ⟨_,hd,ho,hn',hz⟩ := five_exact_order hp h8
  have hl' : X^(1/2-δ) < oddQuarterOrder q := by
    by_contra! hh
    have hu : ((4*oddQuarterOrder q:ℕ):ℝ) ≤ X^(1/2-δ/2) := by
      push_cast
      refine (mul_le_mul h4 hh (by positivity) (by positivity)).trans_eq ?_
      rw [← Real.rpow_add hx0,show δ/2+(1/2-δ) = 1/2-δ/2 by ring]
    have hn4 : 0 < 4*oddQuarterOrder q := by positivity
    refine (Finset.mem_sdiff.mp h).2 (mem_union_left _
      (mem_biUnion.mpr ⟨4*oddQuarterOrder q,mem_Icc.mpr ⟨hn4,Nat.le_floor hu⟩,?_⟩))
    rw [Nat.sub_zero,mem_lateFactors hn4]
    exact ⟨hp,hl,hz.dvd⟩
  have hq : 15 < q := by exact_mod_cast (show (15:ℝ) < q by linarith)
  exact ⟨five_gap_divisor hx8 h hd hl',
    (Nat.cast_le.mpr (Nat.le_of_dvd hn hd)).trans_lt hu,
    five_large_order hp h8 hq,ho,hd,roughParts_dvd hx0.le (five_parts hx8 hc) hd,
    mersenne_coprime_dvd (mem_filter.mp hc).2.2 (Nat.mul_dvd_mul_left 4 hd),hz⟩

end MersennePrimes
