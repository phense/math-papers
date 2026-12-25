module

public import MersennePrimes.DuneBound
import Mathlib.Tactic

/-! Comparison of harmonic and logarithmically weighted prime sums at two real scales. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

@[expose] def tidalBand (H B : ℕ) := B.primesLE \ H.primesLE

@[expose] def tidalMass (H B : ℕ) := ∑ p ∈ tidalBand H B, (1:ℝ)/p

@[expose] def tidalGood (H B : ℕ) :=
  ∑ p ∈ (coveSurvivors B).filter (fun p ↦ H < p), (1:ℝ)/p

@[expose] def tidalLog (H B : ℕ) := ∑ p ∈ tidalBand H B, log p/(p:ℝ)

theorem tidalBand_mem {p H B : ℕ} :
    p ∈ tidalBand H B ↔ p.Prime ∧ H < p ∧ p ≤ B := by
  simp only [tidalBand,Finset.mem_sdiff,Nat.mem_primesLE]
  exact ⟨fun ⟨⟨hl,hp⟩,hh⟩ ↦ ⟨hp,lt_of_not_ge (fun h ↦ hh ⟨h,hp⟩),hl⟩,
    fun ⟨hp,hl,hu⟩ ↦ ⟨⟨hu,hp⟩,fun h ↦ hl.not_ge h.1⟩⟩

theorem tidalMass_split (H B : ℕ) :
    tidalMass H B = tidalGood H B + duneLoss H B := by
  have he : (tidalBand H B).filter (fun p ↦ B < (mersenne p).minFac) =
      (coveSurvivors B).filter (fun p ↦ H < p) := by
    ext p
    rw [mem_filter,tidalBand_mem,mem_filter,coveSurvivors_mem]
    tauto
  have hf : (tidalBand H B).filter (fun p ↦ ¬ B < (mersenne p).minFac) = duneBad H B := by
    ext p
    rw [mem_filter,tidalBand_mem,duneBad,mem_filter,Nat.mem_primesLE,not_lt]
    tauto
  rw [tidalMass,← sum_filter_add_sum_filter_not (tidalBand H B)
    (fun p ↦ B < (mersenne p).minFac),he,hf,tidalGood,duneLoss]

theorem tidalMass_compare {H B : ℕ} (ht : 0 < H) :
    log H*tidalMass H B ≤ tidalLog H B ∧ tidalLog H B ≤ log B*tidalMass H B := by
  simp only [tidalLog,tidalMass,mul_sum,← mul_div_assoc,mul_one]
  constructor <;> refine sum_le_sum fun p hp ↦ ?_
  · have hh := (tidalBand_mem.mp hp).2.1
    exact div_le_div_of_nonneg_right (log_le_log (by positivity)
      (Nat.cast_le.mpr hh.le)) (by positivity)
  have hh := tidalBand_mem.mp hp
  exact div_le_div_of_nonneg_right (log_le_log (by exact_mod_cast hh.1.pos)
    (Nat.cast_le.mpr hh.2.2)) (by positivity)

end MersennePrimes
