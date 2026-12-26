module

public import MersennePrimes.AuriGap
import Mathlib.Tactic

/-! Apply the switched estimate to every divisor of the odd predecessor. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem five_multiples {η X : ℝ} (hx : 8 ≤ X) {q d : ℕ} (h : q ∈ fiveClean η X)
    (hd : d ∣ q/4) : q ∈ oddTestMultiples η X d := by
  have hx0 : 0 ≤ X := by linarith
  have hh := (mem_filter.mp h).1
  obtain ⟨hp,hl,hr,_,hs⟩ := (mem_progressionDyad hx0).mp hh
  have he := (five_quarter hx hh).2.2.2.2.1
  refine mem_filter.mpr ⟨(mem_orderDyad hx0).mpr ⟨hp,hl,hr⟩,?_,hs⟩
  exact (Nat.mul_dvd_mul_left 2 hd).trans ⟨2,by omega⟩

theorem five_parts {η X : ℝ} (hx : 8 ≤ X) {q : ℕ} (h : q ∈ fiveClean η X) :
    q/4 ∈ roughParts η X := by
  obtain ⟨h,hs,_⟩ := mem_filter.mp h
  obtain ⟨_,_,_,_,_,_,_,hn,hu,hf⟩ := five_quarter hx h
  exact (mem_roughParts (by linarith : 0 ≤ X)).mpr ⟨hn,hu.le,hs,hf⟩

theorem five_gap_clean {η δ X : ℝ} {q : ℕ} (h : q ∈ fiveGap η δ X) :
    q ∈ fiveClean η X := (Finset.mem_sdiff.mp h).1

theorem five_gap_divisor {η δ X : ℝ} (hx : 8 ≤ X) {q : ℕ} (h : q ∈ fiveGap η δ X)
    {d : ℕ} (hd : d ∣ q/4) (hl : X^(1/2-δ) < d) : X^(1/2+δ) < d := by
  have hx0 : 0 < X := by linarith
  by_contra! hu
  have hc := five_gap_clean h
  refine (Finset.mem_sdiff.mp h).2 (mem_union_right _ (mem_biUnion.mpr ⟨d,
    mem_filter.mpr ⟨roughParts_dvd hx0.le (five_parts hx hc) hd,hl,?_⟩,
    five_multiples hx hc hd⟩))
  rw [← Real.rpow_add hx0,show 1/2-δ+2*δ = 1/2+δ by ring]
  exact hu

end MersennePrimes
