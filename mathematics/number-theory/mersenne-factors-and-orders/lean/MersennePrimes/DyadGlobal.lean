module

public import MersennePrimes.KummerInputs
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-! Accumulate dyadic logarithmic gains without a loss at the first intervals. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem dyad_log_increase (b : ℝ) :
    ∀ᶠ X : ℝ in atTop, 3*(X/(log X)^b) ≤ 2*(2*X/(log (2*X))^b) := by
  have he : Tendsto (fun X : ℝ ↦ log 2 / log X + 1) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := log 2)).div_atTop tendsto_log_atTop).add_const 1
  have hh : Tendsto (fun X : ℝ ↦ (log 2 / log X + 1)^b) atTop (𝓝 1) := by
    simpa using he.rpow_const (p := b) (Or.inl one_ne_zero)
  filter_upwards [hh.eventually (gt_mem_nhds (by norm_num : (1:ℝ) < 4/3)),
    eventually_gt_atTop 1] with X h hx
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  have hl' := log_pos (by linarith : 1 < 2*X)
  have he' : (log (2*X))^b ≤ 4/3*(log X)^b := by
    rw [← div_le_iff₀ (by positivity),← Real.div_rpow hl'.le hl.le,log_mul
      (by norm_num) hx0.ne',add_div,div_self hl.ne']
    exact h.le
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left he' hx0.le]

theorem dyad_log_atTop (b : ℝ) :
    Tendsto (fun X : ℝ ↦ X/(log X)^b) atTop atTop := by
  apply tendsto_atTop.2
  intro M
  let C := |M|+1
  have hc : 0 < C := by unfold C; positivity
  have h := (isLittleO_log_rpow_rpow_atTop b zero_lt_one).bound (inv_pos.mpr hc)
  filter_upwards [h,eventually_gt_atTop 1] with X he hx
  have hv := log_pos hx
  have hx0 := zero_lt_one.trans hx
  rw [Real.rpow_one,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg hx0.le,
    ← div_eq_inv_mul,le_div_iff₀ hc] at he
  rw [le_div_iff₀ (by positivity)]
  exact le_trans (mul_le_mul_of_nonneg_right
    (by unfold C; linarith [le_abs_self M] : M ≤ C) (by positivity)) ((mul_comm _ _).le.trans he)

theorem dyad_real_global {F : ℝ → ℝ} (hf : ∀ X, 1 < X → F X ≤ X)
    {b K : ℝ} (hk : 0 < K) (h : ∀ᶠ X : ℝ in atTop,
      F (2*X) ≤ F X + K*(X/(log X)^b)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, F X ≤ C*(X/(log X)^b) := by
  obtain ⟨Y,hY⟩ := eventually_atTop.mp ((h.and (dyad_log_increase b)).and (eventually_gt_atTop 1))
  have hy := (hY Y le_rfl).2
  have hu (n : ℕ) (X : ℝ) (hx : Y ≤ X) (hx' : X ≤ (2:ℝ)^n*Y) :
      F X ≤ 2*Y+2*K*(X/(log X)^b) := by
    induction n generalizing X with
    | zero =>
      rw [pow_zero,one_mul] at hx'
      have hl := log_pos (hy.trans_le hx)
      have := zero_lt_one.trans (hy.trans_le hx)
      exact (hf X (hy.trans_le hx)).trans ((by linarith : X ≤ 2*Y).trans
        (le_add_of_nonneg_right (by positivity)))
    | succ n ih =>
      by_cases ht : 2*Y ≤ X
      · have hv : Y ≤ X/2 := by linarith
        have h₁ := ih (X/2) hv (by rw [pow_succ] at hx'; linarith)
        have h₂ := (hY _ hv).1.1
        have h₃ := (hY _ hv).1.2
        rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h₂ h₃
        linarith [mul_le_mul_of_nonneg_left h₃ hk.le]
      have hl := log_pos (hy.trans_le hx)
      have := zero_lt_one.trans (hy.trans_le hx)
      exact (hf X (hy.trans_le hx)).trans ((le_of_not_ge ht).trans
        (le_add_of_nonneg_right (by positivity)))
  refine ⟨1+2*K,by positivity,?_⟩
  filter_upwards [(dyad_log_atTop b).eventually (eventually_ge_atTop (2*Y)),
    eventually_ge_atTop Y] with X he hx
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (X/Y) (show (1:ℝ)<2 by norm_num)
  exact (hu n X hx ((div_lt_iff₀ (by linarith : 0 < Y)).mp hn).le).trans (by linarith)

end MersennePrimes
