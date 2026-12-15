module

public import OneSidedSmoothing.Tilt

/-!
# The square-root tilt controls the cost at the pole
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

/-- The two sides are s = 1 (right) and s = -1 (left). -/
def Side (s : ℝ) : Prop := s = 1 ∨ s = -1

structure Dilation (s : ℝ) (ν : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  pos : ∀ᵐ r ∂ν, 0 < r
  side : ∀ᵐ r ∂ν, 0 ≤ s*(r-1)
  int : Integrable id ν

def displacement (ν : Measure ℝ) := ∫ r, |r-1| ∂ν

def coord (d r : ℝ) := |log r| / d

def logLaw (ν : Measure ℝ) (d : ℝ) := tilt ν Real.sqrt (coord d)

def logMean (ν : Measure ℝ) (d : ℝ) := ∫ y, y ∂logLaw ν d

variable {ν : Measure ℝ} {d r s : ℝ}

theorem Side.abs (hs : Side s) : |s| = 1 := by rcases hs with rfl|rfl <;> norm_num

theorem Side.log_eq (hs : Side s) (hr : 0 < r) (he : 0 ≤ s*(r-1)) :
    s * |log r| = log r := by
  rcases hs with rfl|rfl
  · rw [one_mul,abs_of_nonneg (log_nonneg (by linarith : 1 ≤ r))]
  · rw [abs_of_nonpos (log_nonpos hr.le (by linarith)), neg_one_mul,neg_neg]

theorem coord_measurable (d : ℝ) : Measurable (coord d) :=
  (continuous_abs.measurable.comp Real.measurable_log).div_const d

theorem sqrt_gap (hr : 0 < r) : |√r-1| ≤ |r-1| := by
  have he : r-1 = (√r-1)*(√r+1) := by nlinarith [sq_sqrt hr.le]
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ √r+1)]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [sqrt_nonneg r])

theorem exp_gap (t : ℝ) : |t| ≤ |exp (t/2) - exp (-(t/2))| := by
  rcases le_total 0 t with ht|ht
  · have hh := Real.self_le_sinh_iff.mpr (show 0 ≤ t/2 by linarith)
    rw [sinh_eq] at hh
    rw [abs_of_nonneg ht]
    exact (by linarith : t ≤ exp (t/2) - exp (-(t/2))).trans (le_abs_self _)
  · have hh := Real.sinh_le_self_iff.mpr (show t/2 ≤ 0 by linarith)
    rw [sinh_eq] at hh
    rw [abs_of_nonpos ht]
    exact (by linarith : -t ≤ -(exp (t/2) - exp (-(t/2)))).trans (neg_le_abs _)

theorem weighted_log (hr : 0 < r) : √r * |log r| ≤ |r-1| := by
  have ht := exp_gap (log r)
  have he : √r = exp (log r/2) := by rw [Real.exp_half,exp_log hr]
  rw [he]
  refine (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans_eq ?_
  nth_rw 1 [← abs_of_pos (exp_pos (log r/2))]
  rw [← abs_mul,mul_sub,← exp_add,← exp_add,
    add_neg_cancel, exp_zero,add_halves, exp_log hr]

theorem displacement_nonneg (ν : Measure ℝ) : 0 ≤ displacement ν :=
  integral_nonneg (fun _ ↦ abs_nonneg _)

theorem Dilation.disp_int (h : Dilation s ν) :
    Integrable (fun r ↦ |r-1|) ν := by
  have := h.prob
  exact (h.int.sub (integrable_const 1)).abs

theorem Dilation.root (h : Dilation s ν) : Weight ν Real.sqrt := by
  have := h.prob
  refine ⟨sqrt_nonneg,h.pos.mono (fun _ hr ↦ sqrt_pos_of_pos hr),?_⟩
  refine (h.disp_int.add (integrable_const 1)).mono' (by fun_prop) ?_
  filter_upwards [h.pos] with r hr
  rw [Real.norm_of_nonneg (sqrt_nonneg r)]
  change √r ≤ |r-1| + 1
  linarith [(abs_le.mp (sqrt_gap hr)).2]

theorem Dilation.loss (h : Dilation s ν) :
    |average ν Real.sqrt - 1| ≤ displacement ν := by
  have := h.prob
  have he : average ν Real.sqrt - 1 = ∫ r, √r-1 ∂ν := by
    rw [integral_sub h.root.int (integrable_const _)]
    simp [average]
  rw [he, ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae
    (h.root.int.sub (integrable_const _)).norm h.disp_int
    (h.pos.mono fun _ hr ↦ sqrt_gap hr))

theorem Dilation.pole_bound (h : Dilation s ν) (hd : 0 < d) :
    LawAt (logLaw ν d) (logMean ν d) ∧
    average ν Real.sqrt * (d*logMean ν d) ≤ displacement ν := by
  have := h.prob
  have hb (r : ℝ) (hr : 0 < r) : √r * coord d r ≤ |r-1| / d := by
    rw [coord,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (weighted_log hr) hd.le
  have hi : Integrable (fun r ↦ √r * coord d r) ν := by
    refine (h.disp_int.div_const d).mono' (by unfold coord; fun_prop) ?_
    filter_upwards [h.pos] with r hr
    rw [Real.norm_of_nonneg (by unfold coord; positivity : 0 ≤ √r * coord d r)]
    exact hb r hr
  have hm := coord_measurable d
  refine ⟨⟨h.root.prob hm,?_,h.root.integrable hm measurable_id hi,rfl⟩,?_⟩
  · exact tilt_ae ν _ hm (measurableSet_le measurable_const measurable_id)
      (ae_of_all _ fun r ↦ div_nonneg (abs_nonneg _) hd.le)
  · have hh := integral_mono_ae hi (h.disp_int.div_const d) (h.pos.mono hb)
    rw [integral_div] at hh
    have he := h.root.integral hm (show Measurable (fun x : ℝ ↦ x) from measurable_id)
    simp only [smul_eq_mul] at he
    rw [logMean,logLaw,he, mul_left_comm (average ν Real.sqrt),
      mul_inv_cancel_left₀ h.root.avg.ne',mul_comm d]
    exact (le_div_iff₀ hd).mp hh

end Prime

end MathPapers.OneSidedSmoothing
