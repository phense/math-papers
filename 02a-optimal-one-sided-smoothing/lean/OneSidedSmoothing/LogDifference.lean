module

public import OneSidedSmoothing.Resolvent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A bounded approximation to the one-sided logarithm
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace HalfLog

def primitive (u : ℝ → ℝ) (t a : ℝ) :=
  log (a^2+t^2)/2*(hat u t).re + arctan (t/a)*(hat u t).im

def realLog (R t : ℝ) :=
  (log ((R⁻¹)^2 + t^2)-log (1+(R⁻¹)^2*t^2))/2

def angle (R t : ℝ) := arctan (R*t) - arctan (R⁻¹*t)

def cut (u : ℝ → ℝ) (R t : ℝ) := realLog R t * (hat u t).re + angle R t * (hat u t).im

variable {u : ℝ → ℝ} {a R t : ℝ}

theorem kernel_primitive (u : ℝ → ℝ) (t : ℝ) (ha : 0 < a) :
    HasDerivAt (primitive u t) (kernel u a t) a := by
  have hh := ((((hasDerivAt_id' a).pow 2).add_const (t^2)).log
    (show a^2+t^2 ≠ 0 by positivity)).div_const 2
  have he := ((hasDerivAt_const a t).div (hasDerivAt_id' a) ha.ne').arctan
  convert (hh.mul_const (hat u t).re).add (he.mul_const (hat u t).im) using 1
  · rfl
  · unfold kernel
    norm_num
    field_simp
    ring

theorem cut_eq (u : ℝ → ℝ) (hR : 0 < R) (t : ℝ) :
    cut u R t = primitive u t R⁻¹ - primitive u t R + log R*(hat u t).re := by
  have he : log (R^2+t^2) = 2*log R + log (1+(R⁻¹)^2*t^2) := by
    rw [show R^2+t^2 = R^2*(1+(R⁻¹)^2*t^2) by field_simp,
      log_mul (by positivity) (by positivity),log_pow]
    norm_num
  rw [cut,primitive,primitive,realLog,angle,he,div_inv_eq_mul,mul_comm t,div_eq_inv_mul]
  ring_nf

theorem realLog_bound (hR : 1 ≤ R) (ht : 0 < t) : |realLog R t| ≤ |log t| := by
  let c := (R⁻¹)^2
  have hc : 0 ≤ c := sq_nonneg _
  have hh : c ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hR)
  have hp : 0 < c+t^2 := by positivity
  have hq : 0 < 1+c*t^2 := by positivity
  change |(log (c+t^2)-log (1+c*t^2))/2| ≤ _
  rcases le_total t 1 with h | h
  · have hd : t^2 ≤ 1 := pow_le_one₀ ht.le h
    have hu := log_le_log hp (show c+t^2 ≤ 1+c*t^2 by
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hd)])
    have hv := log_le_log (mul_pos (pow_pos ht 2) hq)
      (show t^2*(1+c*t^2) ≤ c+t^2 by
        nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) (sq_nonneg t) hd) hc])
    rw [log_mul (by positivity) hq.ne',log_pow,Nat.cast_ofNat] at hv
    rw [abs_le]
    constructor <;> linarith [neg_le_abs (log t), abs_nonneg (log t)]
  · have hd : 1 ≤ t^2 := one_le_pow₀ h
    have hu := log_le_log hq (show 1+c*t^2 ≤ c+t^2 by
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hd)])
    have hv := log_le_log hp (show c+t^2 ≤ t^2*(1+c*t^2) by
        nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hd (n := 2)) hc])
    rw [log_mul (by positivity) hq.ne',log_pow,Nat.cast_ofNat] at hv
    rw [abs_le]
    constructor <;> linarith [le_abs_self (log t), abs_nonneg (log t)]

theorem cut_bound (hR : 1 ≤ R) (ht : 0 < t) (u : ℝ → ℝ) :
    ‖cut u R t‖ ≤ (|log t|+π)*‖hat u t‖ := by
  have ha : |angle R t| ≤ π := by
    unfold angle
    rw [abs_le]
    constructor <;> linarith [neg_pi_div_two_lt_arctan (R*t), arctan_lt_pi_div_two (R*t),
      neg_pi_div_two_lt_arctan (R⁻¹*t),arctan_lt_pi_div_two (R⁻¹*t)]
  rw [cut,Real.norm_eq_abs,add_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul (realLog_bound hR ht) (Complex.abs_re_le_norm _)
    (abs_nonneg _) (abs_nonneg _))
    (mul_le_mul ha (Complex.abs_im_le_norm _) (abs_nonneg _) pi_pos.le)

theorem cut_limit (ht : 0 < t) (u : ℝ → ℝ) :
    Tendsto (fun R ↦ cut u R t) atTop
      (𝓝 (log t * (hat u t).re + (π/2)*(hat u t).im)) := by
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have he : Tendsto (fun R ↦ realLog R t) atTop (𝓝 (log t)) := by
    have hl := (((hi.pow 2).add_const (t^2)).log (by positivity)).sub
      (((hi.pow 2).mul_const (t^2)).const_add 1 |>.log (by norm_num))
    simpa [realLog,log_pow] using hl.div_const 2
  have ha : Tendsto (fun R ↦ angle R t) atTop (𝓝 (π/2)) := by
    have hh := ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (tendsto_id.atTop_mul_const ht)).sub
      ((continuous_arctan.tendsto _).comp (hi.mul_const t))
    simpa [angle] using hh
  exact (he.mul_const _).add (ha.mul_const _)

end HalfLog

end MathPapers.OneSidedSmoothing
