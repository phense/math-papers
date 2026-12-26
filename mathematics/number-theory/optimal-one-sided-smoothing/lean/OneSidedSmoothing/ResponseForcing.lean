module

public import OneSidedSmoothing.ResponseCoercive

/-!
# Integrability and cancellation of the linear logarithmic forcing
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {p v : ℝ → ℝ} {a t : ℝ}

theorem log_major (ht : 1 ≤ t) (ha : 0 ≤ a) :
    (1+|log t|)*a ≤ 25*t^(-(3/2:ℝ)) + t^2*a^2 := by
  have ht' := zero_lt_one.trans_le ht
  have hl := log_le_self (rpow_nonneg ht'.le (1/4:ℝ))
  rw [log_rpow ht'] at hl
  have hn := one_le_rpow ht (by norm_num : 0 ≤ (1/4:ℝ))
  have hh : 1+|log t| ≤ 5*t^(1/4:ℝ) := by
    rw [abs_of_nonneg (log_nonneg ht)];linarith
  have he : t^(1/4:ℝ) = t^(-(3/4:ℝ)) * t := by rw [← rpow_add_one ht'.ne'];norm_num
  have hf : t^(-(3/2:ℝ)) = (t^(-(3/4:ℝ)))^2 := by
    rw [← rpow_mul_natCast ht'.le];norm_num
  rw [hf]
  rw [he] at hh
  nlinarith only [mul_le_mul_of_nonneg_right hh ha,
    sq_nonneg (5*t^(-(3/4:ℝ)) - t*a),sq_nonneg (5*t^(-(3/4:ℝ))),sq_nonneg (t*a)]

theorem Direction.log_norm (hv : Direction v) :
    IntegrableOn (fun t ↦ (1+|log t|)*‖hat v t‖) (Ioi 0) := by
  have hc := continuous_hat hv.l1
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,integrableOn_union]
  constructor
  · have hi : IntegrableOn (fun _ ↦ (1:ℝ)) (Ioc (0:ℝ) 1) :=
      integrableOn_const (by rw [Real.volume_Ioc];finiteness)
    have hh := (hi.add (log_at_zero zero_lt_one).abs).mul_const (∫ x, |v x|)
    refine hh.mono' (by apply Measurable.aestronglyMeasurable;fun_prop)
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1+|log t|)*‖hat v t‖)]
    exact mul_le_mul_of_nonneg_left (hat_bound _ _) (by positivity)
  · have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1) zero_lt_one
    refine ((hi.const_mul 25).add hv.jet.integrableOn).mono'
      (by apply Measurable.aestronglyMeasurable;fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (1+|log t|)*‖hat v t‖)]
    exact log_major (mem_Ioi.mp ht).le (norm_nonneg _)

theorem Direction.fourier (hv : Direction v) : Integrable (hat v) := by
  have hc := continuous_hat hv.l1
  refine integrable_of_pos_norm hc.aestronglyMeasurable
    (hv.log_norm.mono' hc.aestronglyMeasurable ?_) fun t ↦ by simp [hat_neg]
  exact ae_of_all _ fun t ↦ le_mul_of_one_le_left (norm_nonneg _)
    (le_add_of_nonneg_right (abs_nonneg _))

theorem Direction.weighted (hv : Direction v) : HalfLog.weighted v := by
  have hc := continuous_hat hv.l1
  refine hv.log_norm.mono' (by apply Measurable.aestronglyMeasurable;fun_prop)
    (ae_of_all _ fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ |log t| * ‖hat v t‖)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)

theorem linear_bound (p v : ℝ → ℝ) (t : ℝ) : |linearTerm p v t| ≤ ‖hat v t‖ := by
  refine (Complex.abs_re_le_norm _).trans_eq ?_
  rw [norm_mul,Complex.norm_conj,phase_norm,one_mul]

theorem Direction.forcing_integrable (hv : Direction v) (hp : Window p) :
    IntegrableOn (forcing p v) (Ioi 0) := by
  have hc := continuous_hat hv.l1
  have hd := continuous_hat hp.l1
  refine Integrable.mono' hv.weighted
    (by unfold forcing linearTerm;apply Measurable.aestronglyMeasurable;fun_prop)
    (ae_of_all _ fun t ↦ ?_)
  rw [forcing,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (linear_bound _ _ _) (abs_nonneg _)

def adjusted (p v : ℝ → ℝ) (t : ℝ) :=
  log t*(hat v t).re+π/2*(hat v t).im-forcing p v t

theorem Direction.cancellation (hv : Direction v) (hp : Window p) :
    IntegrableOn (adjusted p v) (Ioi 0) ∧ (∫ t in Ioi 0, adjusted p v t) = -ell p v := by
  have he := HalfLog.cancellation_general hv.toBoth
    (fun x hx ↦ hv.off x (fun h ↦ hx.not_gt h.1)) hv.fourier hv.weighted
  have hc := continuous_hat hv.l1
  have hi : IntegrableOn (fun t ↦ log t*(hat v t).re) (Ioi 0) := by
    refine Integrable.mono' hv.weighted (by apply Measurable.aestronglyMeasurable;fun_prop)
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
  have hj : IntegrableOn (fun t ↦ π/2*(hat v t).im) (Ioi 0) := hv.fourier.im.integrableOn.const_mul _
  have hk := hv.forcing_integrable hp
  have hh : IntegrableOn (fun t ↦ log t*(hat v t).re+π/2*(hat v t).im) (Ioi 0) := hi.add hj
  refine ⟨hh.sub hk,?_⟩
  unfold adjusted ell
  rw [integral_sub hh hk,integral_add hi hj,integral_const_mul,he]
  ring

end Response

end MathPapers.OneSidedSmoothing
