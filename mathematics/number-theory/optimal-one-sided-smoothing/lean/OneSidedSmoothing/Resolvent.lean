module

public import OneSidedSmoothing.Dual
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Half-line cancellation against a resolvent
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace HalfLog

def impulse (a : ℝ) := (Ioi (0:ℝ)).indicator (fun x ↦ exp (-a*x))

def kernel (u : ℝ → ℝ) (a t : ℝ) :=
  (a*(hat u t).re - t*(hat u t).im)/(a^2+t^2)

variable {u : ℝ → ℝ} {a : ℝ}

theorem impulse_both (ha : 0 < a) : Both (impulse a) := by
  have hi : Integrable (impulse a) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).integrable_indicator measurableSet_Ioi
  refine ⟨hi,(memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr ?_⟩
  have hh : Integrable (impulse (a+a)) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(a+a) < 0) 0).integrable_indicator measurableSet_Ioi
  refine hh.congr (ae_of_all _ fun x ↦ ?_)
  by_cases hx : 0 < x
  · simp only [impulse,indicator_of_mem (mem_Ioi.mpr hx),sq,← exp_add]
    ring_nf
  · simp [impulse,hx]

theorem impulse_transform (ha : 0 < a) (t : ℝ) :
    hat (impulse a) t = 1/((a:ℂ)-t*Complex.I) := by
  let z : ℂ := -a + t*Complex.I
  have hz : z.re < 0 := by simp [z,ha]
  have he : (fun x ↦ wave t x * (impulse a x:ℂ)) =
      (Ioi (0:ℝ)).indicator (fun x ↦ Complex.exp (z*x)) := by
    funext x
    by_cases h : 0 < x
    · simp only [impulse,indicator_of_mem (mem_Ioi.mpr h),wave,Complex.ofReal_exp,
        ← Complex.exp_add,z]
      push_cast
      ring_nf
    · simp [impulse,h]
  rw [hat,he,integral_indicator measurableSet_Ioi,integral_exp_mul_complex_Ioi hz]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  rw [show z = -((a:ℂ)-t*Complex.I) by unfold z; ring]
  simp only [div_neg,neg_div,neg_neg,one_div]

theorem kernel_eq (u : ℝ → ℝ) (ha : 0 < a) (t : ℝ) :
    kernel u a t = (hat u t * hat (impulse a) t).re := by
  rw [impulse_transform ha,← mul_div_assoc,mul_one,Complex.div_re]
  simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,sub_zero,add_zero,
    mul_one,zero_sub,Complex.normSq_apply,kernel]
  ring

theorem kernel_zero (hu : Both u) (hs : ∀ x ≤ 0, u x = 0) (ha : 0 < a) :
    (∫ t in Ioi 0, kernel u a t) = 0 := by
  have hv := impulse_both ha
  have hh := hu.hat_convolution hv 0
  have he (x : ℝ) : u x * impulse a (0-x) = 0 := by
    rcases le_or_gt x 0 with hx | hx
    · simp [hs x hx]
    · rw [impulse,indicator_of_notMem (notMem_Ioi.mpr (by linarith : 0-x ≤ 0)),mul_zero]
  simp only [wave_zero,one_mul,he,integral_zero,Complex.ofReal_zero,mul_zero] at hh
  have hi : Integrable (fun t ↦ hat u t * hat (impulse a) t) :=
    hu.hat_two.integrable_mul hv.hat_two
  have hm : Integrable (fun t ↦ (hat u t * hat (impulse a) t).re) := hi.re
  have hn (t : ℝ) : (hat u (-t) * hat (impulse a) (-t)).re =
      (hat u t * hat (impulse a) t).re := by rw [hat_neg,hat_neg,← map_mul,Complex.conj_re]
  have hr := congrArg Complex.re hh
  rw [show (∫ t, hat u t * hat (impulse a) t).re =
    ∫ t, (hat u t * hat (impulse a) t).re from (integral_re hi).symm,
    integral_even_half hm hn,Complex.zero_re] at hr
  simp_rw [kernel_eq u ha]
  linarith

theorem kernel_bound (u : ℝ → ℝ) (ha : 0 < a) (t : ℝ) :
    ‖kernel u a t‖ ≤ ‖hat u t‖/a := by
  rw [Real.norm_eq_abs,kernel_eq u ha,impulse_transform ha]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_div,norm_one,← mul_div_assoc,mul_one]
  refine div_le_div_of_nonneg_left (norm_nonneg _) ha ?_
  simpa using Complex.re_le_norm ((a:ℂ)-t*Complex.I)

end HalfLog

end MathPapers.OneSidedSmoothing
