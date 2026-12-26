module

public import MersennePrimes.PrimaryMoving
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! One prime contributes a cutoff reciprocal integral to the count of distinct bases. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology MeasureTheory

@[expose] def divisorKernel (q : ℕ) (t : ℝ) :=
  if (q:ℝ) ≤ t then t⁻¹ else 0

theorem divisorKernel_integrable {L Y : ℝ} (hl : 0 < L) (hy : L ≤ Y) (q : ℕ) :
    IntervalIntegrable (divisorKernel q) volume L Y := by
  have hh : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume L Y := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hy]
    exact continuousOn_id.inv₀ fun x hx ↦ (hl.trans_le hx.1).ne'
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hy] at hh ⊢
  have he : divisorKernel q = (Set.Ici (q:ℝ)).indicator (fun t : ℝ ↦ t⁻¹) := by
    funext t
    simp [divisorKernel,Set.indicator]
  rw [he]
  exact hh.indicator measurableSet_Ici

theorem divisorKernel_before {L Y : ℝ} (hy : L ≤ Y) {q : ℕ} (hq : Y ≤ q) :
    ∫ t : ℝ in L..Y, divisorKernel q t = 0 := by
  calc
    _ = ∫ _ : ℝ in L..Y, (0:ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hy
      intro t ht
      exact ite_eq_right (ht.2.trans_le hq).not_ge
    _ = _ := by simp

theorem divisorKernel_after {L Y : ℝ} (hl : 0 < L) (hy : L ≤ Y) {q : ℕ} (hq : (q:ℝ) ≤ L) :
    ∫ t : ℝ in L..Y, divisorKernel q t = log Y - log L := by
  calc
    _ = ∫ t : ℝ in L..Y, t⁻¹ := by
      apply intervalIntegral.integral_congr_Ioo_of_le hy
      intro t ht
      exact ite_eq_left (hq.trans ht.1.le)
    _ = _ := by
      rw [integral_inv_of_pos hl (hl.trans_le hy),log_div (hl.trans_le hy).ne' hl.ne']

theorem divisorKernel_shift {L Y a : ℝ} (hl0 : 0 < L) (hy : L ≤ Y) {q : ℕ}
    (hq : 0 < q) (ha : a ≤ log q) :
    log Y - log q ≤ (if (q:ℝ) ≤ L then log L-a else 0) +
      ∫ t : ℝ in L..Y, divisorKernel q t := by
  have hq0 : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  by_cases h : (q:ℝ) ≤ L
  · rw [ite_eq_left h,divisorKernel_after hl0 hy h]
    linarith
  rw [ite_eq_right h,zero_add]
  have h' := (not_le.mp h).le
  rcases le_total Y (q:ℝ) with hh|hh
  · rw [divisorKernel_before hy hh]
    exact sub_nonpos.mpr (log_le_log (hl0.trans_le hy) hh)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (divisorKernel_integrable hl0 h' q) (divisorKernel_integrable hq0 hh q),
    divisorKernel_before h' le_rfl,divisorKernel_after hq0 hh le_rfl,zero_add]

theorem divisorKernel_bound {L Y : ℝ} (hl : 1 ≤ L) (hy : L ≤ Y) {q : ℕ} (hq : 0 < q) :
    log Y - log q ≤ (if (q:ℝ) ≤ L then log L else 0) +
      ∫ t : ℝ in L..Y, divisorKernel q t := by
  simpa only [sub_zero] using divisorKernel_shift (zero_lt_one.trans_le hl) hy hq
    (log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast hq))

end MersennePrimes
