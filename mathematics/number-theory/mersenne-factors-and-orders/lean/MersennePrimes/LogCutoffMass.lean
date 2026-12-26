module

public import MersennePrimes.LogCutoff
import Mathlib.Tactic

/-! Pay the harmonic cost of omitting the primes through twice the logarithm. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

@[expose] def cutoffRatio (X : ℝ) := log (log X)/log X

@[expose] def cutoffLoss : ℝ := 2+log 2-log cutoffPower

theorem cutoffLoss_pos : 0 < cutoffLoss := by
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  have hn := log_neg cutoffPower_range.1 (by norm_num [cutoffPower])
  unfold cutoffLoss
  linarith

theorem cutoffRatio_range :
    ∀ᶠ X : ℝ in atTop, 0 < cutoffRatio X ∧ cutoffRatio X ≤ 1 ∧ 1/log X ≤ cutoffRatio X := by
  filter_upwards [tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop 1)]
    with X hx h
  have hl := zero_lt_one.trans hx
  have hh := log_pos hx
  unfold cutoffRatio
  exact ⟨by positivity,(div_le_one hl).mpr (by linarith [log_le_sub_one_of_pos hl]),
    div_le_div_of_nonneg_right h hl.le⟩

theorem cutoffPrimes_mass (hh : PrimeHarmonicEstimate) :
    ∀ᶠ X : ℝ in atTop, -log (cutoffRatio X)-cutoffLoss ≤
      ∑ l ∈ cutoffPrimes X, 1/(l:ℝ) := by
  obtain ⟨M,hM⟩ := hh
  have ht : Tendsto (fun X ↦ 2*log X) atTop atTop :=
    tendsto_log_atTop.const_mul_atTop (by norm_num)
  filter_upwards [ht.eventually hM,(tendsto_rpow_atTop cutoffPower_range.1).eventually hM,
    cutoffPrimes_level,tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    eventually_gt_atTop 1] with X h1 h2 he hl hx
  have hu : Nat.primesLE ⌊2*log X⌋₊ ⊆ Nat.primesLE ⌊X^cutoffPower⌋₊ := by
    intro l hh'
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hh'
    exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.floor_mono he),hp⟩
  have hx0 := zero_lt_one.trans hx
  have hL := log_pos hx
  have hl1 := log_pos (show 1 < log X by linarith)
  have hl2 : log (log (2*log X)) ≤ log 2+log (log (log X)) := by
    rw [← log_mul (by norm_num) hl1.ne']
    apply log_le_log (log_pos (by linarith))
    rw [log_mul (by norm_num) hL.ne']
    linarith [log_le_log (by norm_num : (0:ℝ) < 2) hl]
  rw [cutoffPrimes,sum_sdiff_eq_sub hu,cutoffRatio,log_div hl1.ne' hL.ne',cutoffLoss]
  rw [Real.log_rpow hx0,log_mul cutoffPower_range.1.ne' hL.ne'] at h2
  linarith [(abs_le.mp h1).2,(abs_le.mp h2).1]

end MersennePrimes
