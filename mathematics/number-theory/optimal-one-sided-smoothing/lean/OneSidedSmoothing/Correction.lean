module

public import OneSidedSmoothing.GridError

/-!
# The reciprocal weight constant and an integrated uniform comparison
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

def major (y : ℝ) := log y * y^(-(4/3:ℝ))
def correction (y : ℝ) := log y * (weight y - 1/y)
def spectralConstant : ℝ := 2 * ∫ y in Ici 1, correction y
def errorConstant : ℝ := 2 * gridFactor * ∫ y in Ici 1, major y

variable {y M h : ℝ} {f : ℝ → ℝ}

theorem major_nonneg (hy : 1 ≤ y) : 0 ≤ major y :=
  mul_nonneg (log_nonneg hy) (rpow_nonneg (zero_le_one.trans hy) _)

theorem major_integrable : IntegrableOn major (Ici 1) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : -(7/6:ℝ) < -1) zero_lt_one
  refine (hi.const_mul 6).mono' (by unfold major; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hy' := zero_lt_one.trans (mem_Ioi.mp hy)
  rw [Real.norm_of_nonneg (major_nonneg (mem_Ioi.mp hy).le),major]
  have hl := log_le_self (rpow_nonneg hy'.le (1/6:ℝ))
  rw [log_rpow hy'] at hl
  have he : y^(-(7/6:ℝ)) = y^(1/6:ℝ)*y^(-(4/3:ℝ)) := by
    rw [← rpow_add hy']; norm_num
  rw [he]
  linarith [mul_le_mul_of_nonneg_right hl (rpow_nonneg hy'.le (-(4/3:ℝ)))]

theorem log_div_sq_integrable :
    IntegrableOn (fun y : ℝ ↦ log y / y^2) (Ici 1) := by
  refine major_integrable.mono' (by apply Measurable.aestronglyMeasurable; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
  have hy' := zero_lt_one.trans_le (mem_Ici.mp hy)
  rw [Real.norm_of_nonneg (div_nonneg (log_nonneg hy) (sq_nonneg _)),div_eq_mul_inv,major]
  apply mul_le_mul_of_nonneg_left _ (log_nonneg hy)
  rw [← Real.rpow_natCast y 2, ← Real.rpow_neg hy'.le]
  exact Real.rpow_le_rpow_of_exponent_le hy (by norm_num)

theorem correction_integrable : IntegrableOn correction (Ici 1) := by
  refine (log_div_sq_integrable.const_mul (2001*ratioBound)).mono'
    (by apply Measurable.aestronglyMeasurable; unfold correction; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
  rw [Real.norm_eq_abs,correction, abs_mul,abs_of_nonneg (log_nonneg hy)]
  refine (mul_le_mul_of_nonneg_left (weight_error hy) (log_nonneg hy)).trans_eq ?_
  ring

def model (f : ℝ → ℝ) (h y : ℝ) := log y * (1/y) * f (h*y)

def sampled (f : ℝ → ℝ) (h y : ℝ) := log y * weight y * f (h*scaledOrdinate y)

theorem Test.model_integrable (hf : Test f M) (hh : 0 < h) :
    IntegrableOn (model f h) (Ici 1) := by
  have hc := hf.cont
  refine (log_div_sq_integrable.const_mul (M/h)).mono'
    (by apply Measurable.aestronglyMeasurable; unfold model; fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
  have hy' := zero_lt_one.trans_le (mem_Ici.mp hy)
  have hn := mul_nonneg (log_nonneg hy) (one_div_pos.mpr hy').le
  rw [model,Real.norm_of_nonneg (mul_nonneg hn (hf.bound _).1)]
  refine (mul_le_mul_of_nonneg_left (hf.decay _ (mul_pos hh hy')) hn).trans_eq ?_
  ring

theorem Test.comparison (hf : Test f M) (hh : 0 < h) (hh' : h ≤ 1) :
    IntegrableOn (sampled f h) (Ici 1) ∧
    |2 * (∫ y in Ici 1, sampled f h y) - 2 * (∫ y in Ici 1, model f h y) -
      spectralConstant| ≤ errorConstant * M * h^((3:ℝ)⁻¹) := by
  let G (y : ℝ) := sampled f h y - model f h y - correction y
  let K := gridFactor*M*h^((3:ℝ)⁻¹)
  have hc := hf.cont
  have hb : ∀ᵐ y ∂volume.restrict (Ici 1), ‖G y‖ ≤ K * major y := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    have he : G y = log y * gridError f h y := by
      unfold G sampled model correction gridError
      ring
    rw [he, Real.norm_eq_abs,abs_mul,abs_of_nonneg (log_nonneg hy)]
    refine (mul_le_mul_of_nonneg_left (hf.grid_error hh hh' hy) (log_nonneg hy)).trans_eq ?_
    unfold major K
    ring
  have hi : IntegrableOn G (Ici 1) :=
    (major_integrable.const_mul K).mono' (by
      apply Measurable.aestronglyMeasurable
      unfold G sampled model correction
      fun_prop) hb
  have hj := hf.model_integrable hh
  have hk : IntegrableOn (sampled f h) (Ici 1) := by
    refine ((hi.add correction_integrable).add hj).congr_fun ?_ measurableSet_Ici
    intro x _
    simp [G]
  refine ⟨hk,?_⟩
  have ht := norm_integral_le_of_norm_le (major_integrable.const_mul K) hb
  have ha : IntegrableOn (fun y ↦ sampled f h y - model f h y) (Ici 1) := hk.sub hj
  unfold G at ht
  rw [Real.norm_eq_abs,integral_sub ha correction_integrable,integral_sub hk hj,
    integral_const_mul] at ht
  unfold spectralConstant errorConstant
  rw [← mul_sub,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold K at ht
  linarith

end Prime

end MathPapers.OneSidedSmoothing
