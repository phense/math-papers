module

public import MersennePrimes.CoveMass
import Mathlib.Tactic

/-! Transfer a fixed power estimate to a common roughness threshold. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

@[expose] def coveSurvivors (B : ℕ) :=
  B.primesLE.filter (fun p ↦ B < (mersenne p).minFac)

@[expose] def covePower (d : ℝ) (k : ℕ) :=
  k.primesLE.filter (fun p : ℕ ↦ (p:ℝ)^d < ((mersenne p).minFac:ℝ))

theorem coveSurvivors_mem {B p : ℕ} :
    p ∈ coveSurvivors B ↔ p ≤ B ∧ p.Prime ∧ B < (mersenne p).minFac := by
  simp only [coveSurvivors,mem_filter,Nat.mem_primesLE,and_assoc]

theorem coveSurvivors_cover {B k : ℕ} (hk : k ≤ B) {d : ℝ} (hd : 1 < d) :
    covePower d k ⊆ ((coveSurvivors B).filter (fun p ↦ p ≤ k)) ∪
      Icc 1 ⌊(B:ℝ)^(1/d)⌋₊ := by
  intro p hp
  obtain ⟨hl,hu⟩ := mem_filter.mp hp
  obtain ⟨ht,hq⟩ := Nat.mem_primesLE.mp hl
  rcases le_or_gt p ⌊(B:ℝ)^(1/d)⌋₊ with hh|hh
  · exact mem_union_right _ (mem_Icc.mpr ⟨hq.pos,hh⟩)
  have he : (B:ℝ)^(1/d) < p := Nat.lt_of_floor_lt hh
  have ha := rpow_lt_rpow (by positivity) he (by linarith : 0 < d)
  rw [← rpow_mul (by positivity),one_div_mul_cancel (by linarith : d ≠ 0),rpow_one] at ha
  exact mem_union_left _ (mem_filter.mpr ⟨coveSurvivors_mem.mpr
    ⟨ht.trans hk,hq,Nat.cast_lt.mp (ha.trans hu)⟩,ht⟩)

theorem coveSurvivors_count {B k : ℕ} (hk : k ≤ B) {d : ℝ} (hd : 1 < d) :
    ((covePower d k).card:ℝ) ≤
      (((coveSurvivors B).filter (fun p ↦ p ≤ k)).card:ℝ) + (B:ℝ)^(1/d) := by
  have hh := (card_le_card (coveSurvivors_cover hk hd)).trans (card_union_le _ _)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
  have he := Nat.cast_le (α:=ℝ) |>.mpr hh
  rw [Nat.cast_add] at he
  exact he.trans (add_le_add_right (Nat.floor_le (by positivity)) _)

end MersennePrimes
