module

public import OneSidedSmoothing.Pole

/-!
# Recovering an arbitrary bounded logarithmic test on either side
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {p : ℝ → ℝ} {μ : Measure ℝ} {d s x y M : ℝ}

theorem exp_sub_le (hx : x ≤ M) (y : ℝ) :
    exp x - exp y ≤ |x-y| * exp M := by
  have he := mul_le_mul_of_nonneg_right (add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add,sub_add_cancel] at he
  exact le_trans (by linarith : exp x - exp y ≤ (x-y)*exp x)
    (mul_le_mul (le_abs_self _) (exp_le_exp.mpr hx) (exp_pos _).le (abs_nonneg _))

theorem exp_gap_le (hx : x ≤ M) (hy : y ≤ M) :
    |exp x - exp y| ≤ |x-y| * exp M :=
  abs_sub_le_iff.mpr ⟨exp_sub_le hx y,by rw [abs_sub_comm]; exact exp_sub_le hy x⟩

def bias (s d y : ℝ) := exp (-(s*d*y/2))
def ratioMap (s d y : ℝ) := exp (s*d*y)
def unbias (μ : Measure ℝ) (s d : ℝ) := tilt μ (bias s d) (ratioMap s d)

theorem Side.size (hs : Side s) (hd : 0 < d) (hy : y ∈ Icc (0 : ℝ) 8) :
    |s*d*y| ≤ 8*d := by
  rw [abs_mul,abs_mul,hs.abs,abs_of_pos hd,abs_of_nonneg hy.1,one_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hy.2 hd.le

theorem Side.bias_bounds (hs : Side s) (hd : 0 < d) (hy : y ∈ Icc (0 : ℝ) 8) :
    bias s d y ∈ Icc (exp (-(4*d))) (exp (4*d)) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hs.size hd hy)
  exact ⟨exp_le_exp.mpr (by linarith),exp_le_exp.mpr (by linarith)⟩

theorem Side.ratio_side (hs : Side s) (hd : 0 < d) (hy : 0 ≤ y) :
    0 ≤ s*(ratioMap s d y - 1) := by
  unfold ratioMap
  rcases hs with rfl|rfl
  · rw [one_mul,one_mul]
    exact sub_nonneg.mpr (one_le_exp (by positivity))
  · rw [neg_one_mul,neg_one_mul,neg_mul,neg_nonneg,sub_nonpos]
    exact Real.exp_le_one_iff.mpr (by nlinarith)

theorem Side.coord_ratio (hs : Side s) (hd : 0 < d) (hy : 0 ≤ y) :
    coord d (ratioMap s d y) = y := by
  rw [coord,ratioMap,log_exp,abs_mul,abs_mul,hs.abs,abs_of_pos hd,abs_of_nonneg hy,
    one_mul,mul_div_cancel_left₀ _ hd.ne']

theorem bias_cancel (s d y : ℝ) : bias s d y * √(ratioMap s d y) = 1 := by
  rw [bias,ratioMap,← exp_half,← exp_add,neg_add_cancel,exp_zero]

theorem bias_ratio (s d y : ℝ) : bias s d y * ratioMap s d y = exp (s*d*y/2) := by
  rw [bias,ratioMap,← exp_add]
  ring_nf

theorem Side.weight [IsProbabilityMeasure μ] (hs : Side s) (hd : 0 < d)
    (hb : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 8) : Weight μ (bias s d) := by
  refine ⟨fun _ ↦ (exp_pos _).le, ae_of_all _ fun _ ↦ exp_pos _,
    Integrable.of_bound (by unfold bias; fun_prop) (exp (4*d)) ?_⟩
  filter_upwards [hb] with y hy
  rw [Real.norm_of_nonneg (show 0 ≤ bias s d y from (exp_pos _).le)]
  exact (hs.bias_bounds hd hy).2

theorem Side.unbias_dilation [IsProbabilityMeasure μ] (hs : Side s) (hd : 0 < d)
    (hb : ∀ᵐ y ∂μ, y ∈ Icc (0 : ℝ) 8) : Dilation s (unbias μ s d) := by
  have hw := hs.weight hd hb
  have hm : Measurable (ratioMap s d) := by unfold ratioMap; fun_prop
  refine ⟨hw.prob hm,?_,?_,hw.integrable hm measurable_id ?_⟩
  · exact tilt_ae μ _ hm measurableSet_Ioi (ae_of_all _ fun _ ↦ exp_pos _)
  · refine tilt_ae μ _ hm (show MeasurableSet {r : ℝ | 0 ≤ s*(r-1)} from
      measurableSet_le measurable_const (by fun_prop)) ?_
    exact hb.mono fun _ hy ↦ hs.ratio_side hd hy.1
  · simp only [id_eq,smul_eq_mul,bias_ratio]
    refine Integrable.of_bound (by fun_prop) (exp (4*d)) ?_
    filter_upwards [hb] with y hy
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr (by linarith [(abs_le.mp (hs.size hd hy)).2])

end Prime

end MathPapers.OneSidedSmoothing
