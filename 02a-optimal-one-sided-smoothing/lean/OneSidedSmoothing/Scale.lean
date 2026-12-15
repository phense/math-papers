module

public import OneSidedSmoothing.Constant

/-!
# The scale of the optimal prime smoothing and the vanishing errors
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

/-- With u = log x this is 2π times the natural logarithmic width. -/
def scale (u : ℝ) := u * exp (-(u/2))

def Z (u : ℝ) := u/2 - log u

theorem scale_pos {u : ℝ} (hu : 0 < u) : 0 < scale u :=
  mul_pos hu (exp_pos _)

theorem log_scale {u : ℝ} (hu : 0 < u) : log (scale u) = -Z u := by
  rw [scale,log_mul hu.ne' (exp_pos _).ne',log_exp,Z]
  ring

theorem scale_le_one : ∀ᶠ u in atTop, scale u < 1 := by
  filter_upwards [eventually_gt_atTop (4 : ℝ)] with u hu
  have he := add_one_le_exp (u/4)
  have he' : u < exp (u/2) := by
    rw [show u/2 = u/4+u/4 by ring,exp_add]
    nlinarith [sq_nonneg (u/4-1),mul_self_le_mul_self (by linarith : 0 ≤ u/4+1) he]
  rw [scale,exp_neg,← div_eq_mul_inv,div_lt_iff₀ (exp_pos _),one_mul]
  exact he'

theorem power_exp_limit (n : ℕ) :
    Tendsto (fun u : ℝ ↦ u^n * exp (-(u/2))) atTop (𝓝 0) := by
  have ht : Tendsto (fun u : ℝ ↦ u/2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hd := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp ht).const_mul ((2:ℝ)^n)
  rw [mul_zero] at hd
  refine hd.congr' (Eventually.of_forall fun u ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [← mul_assoc,← mul_pow,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem power_scale_limit (n : ℕ) :
    Tendsto (fun u : ℝ ↦ u^n * scale u) atTop (𝓝 0) := by
  simpa only [pow_succ, scale, mul_assoc] using power_exp_limit (n+1)

theorem scale_limit : Tendsto scale atTop (𝓝 0) := by
  simpa only [pow_zero,one_mul] using power_scale_limit 0

theorem root_scale_limit (n : ℕ) :
    Tendsto (fun u : ℝ ↦ u^n * scale u^((3:ℝ)⁻¹)) atTop (𝓝 0) := by
  have h := (power_scale_limit (n*3)).rpow_const (p := (3:ℝ)⁻¹) (by right; norm_num)
  rw [Real.zero_rpow (by norm_num : (3:ℝ)⁻¹ ≠ 0)] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [pow_mul,mul_rpow (by positivity) (scale_pos hu).le]
  have hr := Real.pow_rpow_inv_natCast (pow_nonneg hu.le n) (by decide : (3:ℕ) ≠ 0)
  simp only [Nat.cast_ofNat] at hr
  rw [hr]

theorem allowance_limit (c : ℝ) (n : ℕ) :
    Tendsto (fun u : ℝ ↦ allowance (c*u^n) (scale u)) atTop (𝓝 0) := by
  have h := ((root_scale_limit n).const_mul (errorConstant*c)).add
    ((power_scale_limit n).const_mul (2*c))
  rw [mul_zero,mul_zero,add_zero] at h
  refine h.congr' (Eventually.of_forall fun u ↦ ?_)
  unfold allowance
  ring

theorem log_ratio (n : ℕ) :
    Tendsto (fun u : ℝ ↦ (log u)^n/u) atTop (𝓝 0) := by
  simpa only [one_mul,add_zero] using tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero

theorem relative_Z : Tendsto (fun u : ℝ ↦ Z u/u) atTop (𝓝 (1/2)) := by
  have h := (log_ratio 1).const_sub (1/2)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [Z, pow_one]
  field_simp

theorem Z_limit : Tendsto Z atTop atTop := by
  refine (tendsto_id.atTop_mul_pos (by norm_num : (0 : ℝ) < 1/2) relative_Z).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  exact mul_div_cancel₀ _ hu.ne'

theorem width_loss_limit :
    Tendsto (fun u ↦ (u+2*log (scale u))^2 / (-log (scale u))) atTop (𝓝 0) := by
  have h := ((log_ratio 2).const_mul 4).div relative_Z (by norm_num)
  rw [mul_zero,zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ),Z_limit.eventually (eventually_gt_atTop 0)]
    with u hu hz
  dsimp only [Pi.div_apply]
  rw [log_scale hu,neg_neg,show u + 2 * -Z u = 2*log u by unfold Z; ring]
  field_simp
  ring

theorem loss_limit :
    Tendsto (fun u ↦ loss u (scale u) (1/u^4) (4*u^4)) atTop (𝓝 0) := by
  have hh : Tendsto (fun u : ℝ ↦ u * (1/u^4)) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0) (α := ℝ)).inv_tendsto_atTop
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    dsimp only [Pi.inv_apply]
    field_simp
  simpa only [loss,add_zero] using (width_loss_limit.add hh).add (allowance_limit 4 4)

end Prime

end MathPapers.OneSidedSmoothing
