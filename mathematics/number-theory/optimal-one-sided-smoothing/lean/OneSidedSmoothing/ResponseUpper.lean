module

public import OneSidedSmoothing.ZoomLimit

/-!
# Recovery of the full quadratic comparison by supported densities
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {p v : ℝ → ℝ} {d t b : ℝ}

def supportMajor (v : ℝ → ℝ) (t : ℝ) :=
  1680*(‖hat v t‖^2 + jetWeight v t) + (1+|log t|)*‖hat v t‖

theorem Direction.support_major (hv : Direction v) :
    IntegrableOn (supportMajor v) (Ioi 0) :=
  (((hv.hat_two.norm.integrable_sq.add hv.jet).const_mul 1680).integrableOn).add hv.log_norm

theorem zoom_major (hp : Best p) (hv : Tangent v) (hd : d ∈ Ioc (0:ℝ) (1/6)) (ht : 0 < t) :
    ‖changeFee p (rounded v d) (zoom d*t)‖ ≤ supportMajor v t := by
  obtain ⟨hl,hh⟩ := zoom_bounds hd
  have hz : 0 < zoom d := zero_lt_one.trans_le hl
  have hy := mul_pos hz ht
  have hn := zoom_norm hv hd t
  have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [changeFee,Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (form_nonneg _ _ hy)]
    refine (form_bound hp _ hy).trans ?_
    have hj : (zoom d*t)^2 ≤ 4*t^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    have he := mul_le_mul hj hs (sq_nonneg _) (by positivity)
    unfold jetWeight
    linarith only [he,hs,sq_nonneg ‖hat v t‖]
  · rw [forcing,abs_mul,log_mul hz.ne' ht.ne']
    refine mul_le_mul ?_ ((linear_bound _ _ _).trans hn) (abs_nonneg _) (by positivity)
    refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
    rw [abs_of_nonneg (log_nonneg hl)]
    linarith only [hh,log_le_sub_one_of_pos hz]

theorem change_measurable (hp : Window p) (hv : Both v) : Measurable (changeFee p v) := by
  have hc := continuous_hat hv.l1
  have hd := continuous_hat hp.l1
  exact (form_measurable hp hv).add (by unfold forcing linearTerm;fun_prop)

theorem rounded_limit (hp : Best p) (hv : Direction v) :
    Tendsto (fun d ↦ Q p (rounded v d)+ell p (rounded v d)) (𝓝[>] 0) (𝓝 (Q p v+ell p v)) := by
  have hh : Tendsto (fun d ↦ ∫ t in Ioi 0, changeFee p (rounded v d) (zoom d*t))
      (𝓝[>] 0) (𝓝 (∫ t in Ioi 0, changeFee p v t)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hv.support_major ?_
    · filter_upwards [small_cells] with d hd
      exact ((change_measurable hp.1 (rounded_pulse hv.toTangent hd).1.toBoth).comp
        (measurable_const.mul measurable_id)).aestronglyMeasurable
    · filter_upwards [small_cells] with d hd
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact zoom_major hp hv.toTangent hd ht
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact zoom_fee hp hv.toTangent ht
  have he (w : ℝ → ℝ) (hw : Direction w) : (∫ t in Ioi 0, changeFee p w t) = Q p w+ell p w :=
    integral_add (hw.finite hp) (hw.forcing_integrable hp.1)
  have ht := zoom_tendsto.mul hh
  rw [one_mul,he v hv] at ht
  refine ht.congr' ?_
  filter_upwards [small_cells] with d hd
  have hz := zero_lt_one.trans_le (zoom_bounds hd).1
  rw [integral_comp_mul_left_Ioi (changeFee p (rounded v d)) 0 hz,mul_zero,smul_eq_mul,
    mul_inv_cancel_left₀ hz.ne',he _ (rounded_pulse hv.toTangent hd).1]

theorem shape_upper_of_form (hp : Best p) (hv : Direction v)
    (hb : Q p v+ell p v < b) : ShapeUpper p b := by
  obtain ⟨d,hd,hh⟩ := (small_cells.and ((rounded_limit hp hv).eventually (gt_mem_nhds hb))).exists
  obtain ⟨hw,hg⟩ := rounded_pulse hv.toTangent hd
  obtain ⟨M,hm⟩ := hg.feasible hp
  exact hm.upper hp hw hh

end Response

end MathPapers.OneSidedSmoothing
