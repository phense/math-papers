module

public import MersennePrimes.TidalError
import Mathlib.Tactic

/-! The full leading term survives in every sufficiently broad subpower window. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

theorem tidalLimit {L C : ℝ} (hl : 0 < L) (hi : DuneInput L)
    (hc : 0 < C) (hm : TidalInput C) {H B : ℕ → ℕ}
    (ht : Tendsto H atTop atTop)
    (hu : Tendsto (fun n ↦ tidalSpan (H n) (B n)) atTop atTop)
    (hz : Tendsto (fun n ↦ tidalSpan (H n) (B n)/log (H n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ log (H n)*tidalGood (H n) (B n)/tidalSpan (H n) (B n)) atTop (𝓝 1) := by
  have hh : Tendsto (fun n ↦ log (H n)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)
  have he := (((tendsto_const_nhds (x:=2*C)).div_atTop hu).add hz).add
    ((((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hh).add hz).const_mul L)
  simp only [add_zero,mul_zero] at he
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ he)
  filter_upwards [ht.eventually (tidalError hl hi hc hm),ht.eventually (eventually_ge_atTop 2),
    hu.eventually (eventually_gt_atTop 0)] with n ha hb hx
  have hu' : H n < B n := by
    by_contra! hh'
    have h1 : (1:ℝ) < H n := by exact_mod_cast hb
    have hg : log (B n) ≤ log (H n) := by
      by_cases h : B n = 0
      · simpa only [h,Nat.cast_zero,log_zero] using log_nonneg h1.le
      exact log_le_log (by positivity) (Nat.cast_le.mpr hh')
    exact (sub_pos.mp hx).not_ge hg
  rw [Real.dist_eq]
  exact ha (B n) hu'

end MersennePrimes
