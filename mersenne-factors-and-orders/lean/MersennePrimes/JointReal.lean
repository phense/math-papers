module

public import MersennePrimes.JointFloor
public import MersennePrimes.JointBad
import Mathlib.Tactic

/-! A global bound with the exact logarithmic cost, even for real multipliers close to one. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

open scoped Classical

theorem jointLog_floor {T : ℝ} (ht : 3/2 ≤ T) :
    log ⌊T⌋₊+1 ≤ (1+1/log (3/2))*log T := by
  have ht₁ : 1 ≤ T := by linarith
  have h₀ : (0:ℝ) < ⌊T⌋₊ := Nat.cast_pos.mpr (Nat.le_floor (by simpa using ht₁ :
    ((1:ℕ):ℝ) ≤ T))
  have hl := log_pos (by norm_num : (1:ℝ) < 3/2)
  rw [add_mul,one_mul,one_div,← div_eq_inv_mul]
  exact add_le_add (log_le_log h₀ (Nat.floor_le (zero_le_one.trans ht₁)))
    ((one_le_div hl).mpr (log_le_log (by norm_num) ht))

theorem jointBad_real (hw : WeightedUpper) (hi : SiftEstimate)
    (hh : PrimeHarmonicEstimate) (hd : JointDensity) (ht : JointMean) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ x : ℝ in atTop, ∀ T : ℝ, 1 ≤ T →
      (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ ((mersenne p).minFac:ℝ) ≤ T*p)).card:ℝ) ≤
        L*(x/(log x)^2)*log T := by
  obtain ⟨L,hL,h⟩ := jointBad_global hw hi hh hd ht
  have hl := log_pos (by norm_num : (1:ℝ) < 3/2)
  refine ⟨L*(1+1/log (3/2)),by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with x he hx T hT
  have hx₀ := zero_lt_one.trans hx
  have hx₁ := log_pos hx
  let S := (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ ((mersenne p).minFac:ℝ) ≤ T*p)
  rcases S.eq_empty_or_nonempty with h₀ | ⟨p,hp⟩
  · have := log_nonneg hT
    change (S.card:ℝ) ≤ _
    rw [h₀,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨hs,hu⟩ := mem_filter.mp hp
  have hh := joint_minFac_lower (Nat.prime_of_mem_primesLE hs) hu
  have hsub : S ⊆ (Nat.primesLE ⌊x⌋₊).filter (jointBad ⌊T⌋₊) := by
    intro q hq
    obtain ⟨ha,hb⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨ha,joint_minFac_floor (Nat.prime_of_mem_primesLE ha) hb⟩
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  refine (he ⌊T⌋₊ (Nat.le_floor (by simpa using hT : ((1:ℕ):ℝ) ≤ T))).trans ?_
  exact (mul_le_mul_of_nonneg_left (jointLog_floor hh)
    (by positivity : 0 ≤ L*(x/(log x)^2))).trans_eq (by ring)

end MersennePrimes
