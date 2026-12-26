module

public import OneSidedSmoothing.LogRebate
public import OneSidedSmoothing.WindowDecay

/-!
# High frequency estimates for the logarithmic variation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {p u : ℝ → ℝ} {ν : Measure ℝ} {t : ℝ}

theorem exact_transverse (hu : Variation ν (law (smooth p)) u) (hp : Window p)
    (ht : 1 < t) :
    transverse (hat p t) (hat u t)^2 ≤ 2 * kernel ν t * defect p ν t := by
  have ht' := zero_lt_one.trans ht
  let z := paired p ν t
  have he : z.im = t * transverse (hat p t) (hat u t) := by
    unfold z
    rw [hu.paired_eq hp ht', Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
    rfl
  have hd : ‖z‖ - z.re = t * defect p ν t := by
    unfold z
    rw [norm_paired,defect,mul_div_cancel₀ _ ht'.ne']
  have hn : ‖z‖ = t * kernel ν t := by
    unfold z
    rw [norm_paired,kernel,ite_eq_right ht.not_ge,sub_zero,mul_div_cancel₀ _ ht'.ne']
  have hh : z.im ^ 2 ≤ 2*‖z‖*(‖z‖ - z.re) := by
    nlinarith only [Complex.sq_norm_sub_sq_re z, sq_nonneg (‖z‖ - z.re)]
  rw [he,hd,hn] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ht')
  linarith only [hh]

theorem rotate_error (z v : ℂ) :
    |v.re - (conj (phase z)*v).re| ≤ 2*‖z‖*‖v‖ ∧
    |v.im - transverse z v| ≤ 2*‖z‖*‖v‖ := by
  have h : ‖v - conj (phase z)*v‖ ≤ 2*‖z‖*‖v‖ := by
    rw [← one_sub_mul,← map_one (starRingEnd ℂ),← map_sub, norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_right (phase_bound z) (norm_nonneg _)
  exact ⟨(Complex.abs_re_le_norm _).trans h,(Complex.abs_im_le_norm _).trans h⟩

def logPhase (p : ℝ → ℝ) (t : ℝ) := 2*(log t+2)*‖hat p t‖

theorem rebate_high (hu : Variation ν (law (smooth p)) u) (hp : Window p)
    (ht : 1 < t) :
    logRebate ν (law (smooth p)) u t ≤
      logPhase p t * ‖hat u t‖ + 2 * |transverse (hat p t) (hat u t)| := by
  have ht' := zero_lt_one.trans ht
  have hre : (hat u t).re - linearTerm p u t ≤ 2*‖hat p t‖*‖hat u t‖ :=
    (abs_le.mp (rotate_error (hat p t) (hat u t)).1).2
  have him := (abs_le.mp (rotate_error (hat p t) (hat u t)).2).2
  have h : π/2*(hat u t).im ≤
      2*(2*‖hat p t‖*‖hat u t‖ + |transverse (hat p t) (hat u t)|) := by
    exact mul_le_mul_of_nonneg_left
      (show (hat u t).im ≤ 2*‖hat p t‖*‖hat u t‖ + |transverse (hat p t) (hat u t)| by
        linarith only [him,le_abs_self (transverse (hat p t) (hat u t))])
      (by positivity : 0 ≤ π/2) |>.trans
        (mul_le_mul_of_nonneg_right (by linarith only [pi_lt_four]) (by positivity))
  have hd := defect_nonneg p ν ht'
  rw [hu.cost_split hp ht'] at hd
  rw [logRebate,logKernel,logKernel,logPhase]
  linarith only [h, mul_le_mul_of_nonneg_left hre (log_nonneg ht.le),
    mul_nonneg (log_nonneg ht.le) hd]

theorem twice_cross {d k z l : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ k)
    (hz : z^2 ≤ 2*k*d) :
    2*l*|z| ≤ d + 2*l^2*k := by
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ d + 2*l^2*k)
  rw [mul_pow,sq_abs]
  nlinarith only [sq_nonneg (d-2*l^2*k),mul_le_mul_of_nonneg_left hz (sq_nonneg l)]

theorem high_kernel (ν : Measure ℝ) (ht : 1 < t) : 0 ≤ kernel ν t := by
  rw [kernel,ite_eq_right ht.not_ge,sub_zero]
  exact div_nonneg (norm_nonneg _) (zero_le_one.trans ht.le)

theorem rebate_young (hu : Variation ν (law (smooth p)) u) (hp : Window p)
    (ht : 1 < t) {l : ℝ} (hl : 0 ≤ l) :
    l * logRebate ν (law (smooth p)) u t ≤
      ‖hat u t‖^2 + l^2 * logPhase p t ^ 2 + defect p ν t + 2*l^2*kernel ν t := by
  have h := twice_cross (l := l) (defect_nonneg p ν (zero_lt_one.trans ht))
    (high_kernel ν ht) (exact_transverse hu hp ht)
  refine (mul_le_mul_of_nonneg_left (rebate_high hu hp ht) hl).trans ?_
  nlinarith only [h,sq_nonneg (‖hat u t‖-l*logPhase p t),sq_nonneg ‖hat u t‖,
    sq_nonneg (l*logPhase p t)]

end Prime

end MathPapers.OneSidedSmoothing
