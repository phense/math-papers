module

public import OneSidedSmoothing.ResponseSample
public import OneSidedSmoothing.SquarePrimitive

/-!
# One-sided interval averages and their Fourier multipliers
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

open Regularity (box box_both box_transform)
open Band (corr corr_both corr_hat corr_section)

variable {v : ℝ → ℝ} {a d t : ℝ}

def cell (d : ℝ) := amplify d⁻¹ (box 0 d)
def roll (d : ℝ) (v : ℝ → ℝ) := corr (fun x ↦ cell d (0-x)) v

theorem cell_both (d : ℝ) : Both (cell d) :=
  ⟨(box_both _ _).l1.const_mul _,(box_both _ _).l2.const_mul _⟩

theorem cell_nn (hd : 0 < d) (x : ℝ) : 0 ≤ cell d x := by
  by_cases hx : x ∈ Ioc (0:ℝ) d
  · rw [cell,amplify,box,indicator_of_mem hx,mul_one]; positivity
  · simp [cell,amplify,box,hx]

theorem cell_mass (hd : 0 < d) : (∫ x, cell d x) = 1 := by
  unfold cell amplify box
  rw [integral_const_mul,integral_indicator_const _ measurableSet_Ioc,
    Real.volume_real_Ioc,sub_zero,max_eq_left hd.le,smul_eq_mul,mul_one,inv_mul_cancel₀ hd.ne']

theorem cell_relation (hd : 0 < d) (t : ℝ) :
    (t:ℂ)*Complex.I * hat (cell d) t = ((d⁻¹:ℝ):ℂ) * (wave t d - 1) := by
  rw [cell,amplify_hat,mul_left_comm,box_transform hd.le,wave_zero]

theorem cell_norm (hd : 0 < d) (t : ℝ) : ‖hat (cell d) t‖ ≤ 1 := by
  refine (hat_bound _ _).trans_eq ?_
  simp only [abs_of_nonneg (cell_nn hd _),cell_mass hd]

theorem cell_decay (hd : 0 < d) (ht : 0 < t) :
    t*‖hat (cell d) t‖ ≤ d⁻¹*2 := by
  have hh := congrArg norm (cell_relation hd t)
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,
    Complex.norm_I,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hd)] at hh
  rw [hh]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by simp;norm_num)) (by positivity)

theorem cell_chord (hd : 0 < d) (t : ℝ) :
    ‖hat (cell d) t - 1‖ ≤ |t| * d := by
  have hi := (cell_both d).l1
  have he : (∫ x, (cell d x:ℂ)) = 1 := by rw [integral_complex_ofReal,cell_mass hd];simp
  have hi' : Integrable (fun x ↦ wave t x * (cell d x:ℂ)) := integrable_wave_mul hi.ofReal _
  have hi'' : Integrable (fun x ↦ (cell d x:ℂ)) := hi.ofReal
  rw [hat,← he,← integral_sub hi' hi'']
  refine (norm_integral_le_integral_norm _).trans ?_
  refine le_trans (integral_mono (hi'.sub hi'').norm (hi.const_mul (|t| * d)) (fun x ↦ ?_)) ?_
  · change ‖wave t x * (cell d x:ℂ) - (cell d x:ℂ)‖ ≤ _
    by_cases hx : x ∈ Ioc (0:ℝ) d
    · have h := wave_lipschitz t 0 x
      simp only [wave,Complex.ofReal_zero,zero_mul,Complex.exp_zero,sub_zero,abs_of_pos hx.1] at h
      rw [← sub_one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cell_nn hd _)]
      exact mul_le_mul_of_nonneg_right (h.trans
        (mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _))) (cell_nn hd _)
    · simp [cell,amplify,box,hx]
  · rw [integral_const_mul,cell_mass hd,mul_one]

theorem roll_both (hv : Both v) (d : ℝ) : Both (roll d v) :=
  corr_both ((cell_both d).reflect 0) hv

theorem roll_hat (hv : Integrable v) (d t : ℝ) :
    hat (roll d v) t = hat (cell d) t * hat v t := by
  rw [roll,corr_hat ((cell_both d).reflect 0).l1 hv,hat_reflect,wave_zero,
    one_mul,starRingEnd_self_apply]

theorem roll_value (d : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    roll d v x = ∫ y, cell d y * v (x-y) := by
  simp only [roll,corr,sub_neg_eq_add,zero_add]

theorem roll_off (hv : ∀ x, x ∉ Ioo (0:ℝ) a → v x = 0)
    (d x : ℝ) (hx : x ∉ Ioo (0:ℝ) (a+d)) : roll d v x = 0 := by
  rw [roll_value]
  have he (y : ℝ) : cell d y * v (x-y) = 0 := by
    by_cases hy : y ∈ Ioc (0:ℝ) d
    · rw [hv _ (fun h ↦ hx ⟨by linarith [hy.1,h.1],by linarith [hy.2,h.2]⟩),mul_zero]
    · simp [cell,amplify,box,hy]
  simp only [he,integral_zero]

theorem roll_bound (hv : Both v) (hd : 0 < d) (x : ℝ) :
    |roll d v x| ≤ d⁻¹ * ∫ y, |v y| := by
  have hi : Integrable (fun y ↦ cell d y * v (x-y)) := by
    simpa only [sub_neg_eq_add,zero_add] using! corr_section ((cell_both d).reflect 0) hv x
  rw [roll_value]
  refine abs_integral_le_integral_abs.trans ?_
  refine le_trans (integral_mono hi.abs ((hv.l1.abs.comp_sub_left x).const_mul d⁻¹)
    (fun y ↦ ?_)) ?_
  case refine_2 => rw [integral_const_mul,integral_sub_left_eq_self (fun z ↦ |v z|)]
  rw [abs_mul,abs_of_nonneg (cell_nn hd _)]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  by_cases h : y ∈ Ioc (0:ℝ) d
  · simp [cell,amplify,box,h]
  · simp only [cell,amplify,box,indicator_of_notMem h,mul_zero]; positivity

end Response

end MathPapers.OneSidedSmoothing
