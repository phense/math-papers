module

public import MersennePrimes.RoughPairGap
public import MersennePrimes.PrimitiveLayers
import Mathlib.Tactic

/-! Every surviving prime first divides a Mersenne number at an index beyond the square root. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem seven_gap_clean {η δ X : ℝ} {q : ℕ} (h : q ∈ sevenGap η δ X) :
    q ∈ sevenClean η X := (Finset.mem_sdiff.mp h).1

theorem seven_gap_dyad {η δ X : ℝ} (hx : 0 ≤ X) {q : ℕ} (h : q ∈ sevenGap η δ X) :
    q ∈ sevenDyad X := by
  obtain ⟨hp,hl,hr,he,_⟩ := (mem_sevenWindow hx).mp (mem_filter.mp (seven_gap_clean h)).1
  exact (mem_sevenDyad hx).mpr ⟨hp,hl,hr,he⟩

theorem seven_gap_parts {η δ X : ℝ} (hx : 8 ≤ X) {q : ℕ} (h : q ∈ sevenGap η δ X) :
    q/2 ∈ roughParts η X := by
  have hc := seven_gap_clean h
  obtain ⟨_,hu,h3,_⟩ := seven_half hx (mem_filter.mp hc).1
  exact (mem_roughParts (by linarith : 0 ≤ X)).mpr
    ⟨by omega,hu.le,(mem_filter.mp hc).2,seven_clean_free hx hc⟩

theorem seven_gap_divisor {η δ X : ℝ} (hx : 8 ≤ X) {q : ℕ} (h : q ∈ sevenGap η δ X)
    {d : ℕ} (hd : d ∣ q/2) (hl : X^(1/2-δ) < d) : X^(1/2+δ) < d := by
  have hx0 : 0 < X := by linarith
  by_contra! hu
  refine (Finset.mem_sdiff.mp h).2 (mem_union_right _ (mem_biUnion.mpr ⟨d,
    mem_filter.mpr ⟨roughParts_dvd hx0.le (seven_gap_parts hx h) hd,hl,?_⟩,
    mem_filter.mpr ⟨seven_gap_clean h,hd⟩⟩))
  rw [← Real.rpow_add hx0,show 1/2-δ+2*δ = 1/2+δ by ring]
  exact hu

theorem seven_gap_order {η δ X : ℝ} (hx : 8 ≤ X) {q : ℕ} (h : q ∈ sevenGap η δ X) :
    X^(1/2+δ) < factorOrder q ∧ (factorOrder q:ℝ) < X ∧
      1 < factorOrder q ∧ Odd (factorOrder q) ∧ factorOrder q ∣ q/2 ∧
      factorOrder q ∈ roughParts η X ∧ q ∈ primitiveLayer (factorOrder q) := by
  have hx0 : 0 ≤ X := by linarith
  obtain ⟨hp,hl,_,hr⟩ := (mem_sevenDyad hx0).mp (seven_gap_dyad hx0 h)
  obtain ⟨_,h3,_,hd,he⟩ := seven_order hp hr
  have hd0 : 0 < factorOrder q := by omega
  have hu := (seven_half hx (mem_filter.mp (seven_gap_clean h)).1).2.1
  have hl' : X^(1/2-δ) < factorOrder q := by
    by_contra! hh
    refine (Finset.mem_sdiff.mp h).2 (mem_union_left _
      (mem_biUnion.mpr ⟨factorOrder q,mem_Icc.mpr ⟨hd0,Nat.le_floor hh⟩,?_⟩))
    rw [Nat.sub_zero,mem_lateFactors hd0]
    exact ⟨hp,hl,factorOrder_dvd.mp dvd_rfl⟩
  have ho : Odd (q/2) := Nat.odd_iff.mpr (by omega)
  refine ⟨seven_gap_divisor hx h he hl',
    (Nat.cast_le.mpr (Nat.le_of_dvd (by omega : 0 < q/2) he)).trans_lt hu,
    hd,ho.of_dvd_nat he,he,roughParts_dvd hx0 (seven_gap_parts hx h) he,
    mem_filter.mpr ⟨?_,rfl⟩⟩
  exact Nat.mem_primeFactors.mpr ⟨hp,factorOrder_dvd.mp dvd_rfl,(mersenne_pos.mpr hd0).ne'⟩

end MersennePrimes
