module

public import MersennePrimes.JointOrderCover
public import MersennePrimes.DyadLogLog
import Mathlib.Tactic

/-! A bound without the iterated-logarithm loss, including prime-power orders. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem jointOrder_dyad (hw : WeightedUpper) (hi : SiftEstimate)
    (hh : PrimeHarmonicEstimate) (hd : JointDensity) (ht : JointMean) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      ((powerOrderDyad x).card:ℝ) ≤ B*(x/(log x)^2) := by
  obtain ⟨B,hB,h⟩ := jointRough_bound hw hi hh hd ht
  refine ⟨B+3,by positivity,?_⟩
  filter_upwards [h,jointDepth_log,eventually_ge_atTop 2] with x he hh hx
  have hx₀ : 0 < x := by linarith
  have hl := log_pos (by linarith : 1 < x)
  rw [add_mul]
  refine (jointOrder_error hx).trans (add_le_add he ?_)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hh

theorem jointOrder_count (hw : WeightedUpper) (hi : SiftEstimate)
    (hh : PrimeHarmonicEstimate) (hd : JointDensity) (ht : JointMean) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      (((Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦
        (orderOf (2 : ZMod q)).primeFactors.card ≤ 1)).card:ℝ) ≤ B*(x/(log x)^2) := by
  obtain ⟨B,hB,h⟩ := jointOrder_dyad hw hi hh hd ht
  let P (q : ℕ) := (orderOf (2 : ZMod q)).primeFactors.card ≤ 1
  let _ : DecidablePred P := fun q ↦ inferInstanceAs
    (Decidable ((orderOf (2 : ZMod q)).primeFactors.card ≤ 1))
  have hs := dyad_real_global (fun _ hx ↦ (primeFilteredCount_bounds P hx).2) (b := 2) hB
  have he : ∀ᶠ x : ℝ in atTop,
      primeFilteredCount P (2*x) ≤ primeFilteredCount P x + B*(x/(log x)^(2:ℝ)) := by
    filter_upwards [h] with x hx
    rw [Real.rpow_two]
    exact (primeFilteredCount_step P x).trans (add_le_add_right hx _)
  simpa only [Real.rpow_two,primeFilteredCount,P] using hs he

theorem jointPrime_count (hw : WeightedUpper) (hi : SiftEstimate)
    (hh : PrimeHarmonicEstimate) (hd : JointDensity) (ht : JointMean) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℝ in atTop,
      (((Nat.primesLE ⌊x⌋₊).filter (fun q : ℕ ↦
        (orderOf (2 : ZMod q)).Prime)).card:ℝ) ≤ B*(x/(log x)^2) := by
  obtain ⟨B,hB,h⟩ := jointOrder_count hw hi hh hd ht
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with x he
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) he
  intro q hq
  obtain ⟨h,hp⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨h,by simp [hp]⟩

end MersennePrimes
