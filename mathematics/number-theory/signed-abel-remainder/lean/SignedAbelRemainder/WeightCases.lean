module

public import SignedAbelRemainder.Drift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Exact threshold for an uncorrected single-root error -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

lemma J_top {r : ℝ} (hr : r ≤ 1) : Tendsto (J r) atTop atTop := by
  rcases hr.eq_or_lt with rfl | h
  · refine (tendsto_log_atTop.comp (tendsto_id.atTop_div_const b_pos)).congr' ?_
    filter_upwards [eventually_ge_atTop b] with u hu
    simp [J_eval _ hu]
  have hp := sub_pos.mpr h
  have ht := (tendsto_atTop_add_const_right _ (-(b^(1-r))) (tendsto_rpow_atTop hp))
  refine (ht.atTop_div_const hp).congr' ?_
  filter_upwards [eventually_ge_atTop b] with u hu
  rw [J_eval r hu,ite_eq_right h.ne]
  ring

/-- At r = 1 the drift is logarithmic in u. Below 1 it is a power of u. -/
theorem drift_diverges (rh : RiemannHypothesis) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    {j : ℕ} (hj : 0 < j) :
    Tendsto (fun u ↦ psiIntegral r j u - I r j u + Z r j u) atTop atBot := by
  obtain ⟨_,hc⟩ := corrected_limit rh hr hj
  have hp : 0 < L := log_pos (by linarith [Real.two_le_pi])
  have ht := tendsto_neg_atTop_atBot.comp ((J_top hr').const_mul_atTop hp)
  simpa only [Function.comp_apply,add_neg_cancel_right] using hc.add_atBot ht

theorem drift_converges (rh : RiemannHypothesis) {r : ℝ} (hr : 1 < r)
    {j : ℕ} (hj : 0 < j) :
    ∃ c : ℝ, Tendsto (fun u ↦ psiIntegral r j u - I r j u + Z r j u) atTop (𝓝 c) := by
  have ht : Tendsto (J r) atTop (𝓝 ((0-b^(1-r))/(1-r))) := by
    refine (((tendsto_rpow_neg_atTop (sub_pos.mpr hr)).sub_const (b^(1-r))).div_const
      (1-r)).congr' ?_
    filter_upwards [eventually_ge_atTop b] with u hu
    rw [J_eval r hu,ite_eq_right hr.ne',neg_sub]
  obtain ⟨_,hc⟩ := corrected_limit rh (by linarith : 0 < r) hj
  exact ⟨_,by simpa only [add_sub_cancel_right] using hc.sub (ht.const_mul L)⟩

end
end MathPapers.SignedAbel
