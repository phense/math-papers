module

public import OneSidedSmoothing.IntervalAverage
public import OneSidedSmoothing.Pulse

/-!
# Finite differences of compactly supported zero-mass functions
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {v : ℝ → ℝ} {a d t : ℝ}

def slide (d : ℝ) (v : ℝ → ℝ) (x : ℝ) := v (x-d)
def difference (d : ℝ) (v : ℝ → ℝ) := amplify d⁻¹ (slide d v - v)

theorem slide_both (hv : Both v) (d : ℝ) : Both (slide d v) := by
  have hi : Integrable (slide d v) := hv.l1.comp_sub_right d
  exact ⟨hi,(memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
    (hv.l2.integrable_sq.comp_sub_right d)⟩

theorem slide_hat (d : ℝ) (v : ℝ → ℝ) (t : ℝ) :
    hat (slide d v) t = wave t d * hat v t := by
  rw [hat,← integral_add_right_eq_self _ d,hat,← integral_const_mul]
  simp only [slide,add_sub_cancel_right,wave_add]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only;ring)

theorem difference_both (hv : Both v) (d : ℝ) : Both (difference d v) := by
  have h := (slide_both hv d).sub hv
  exact ⟨h.l1.const_mul _,h.l2.const_mul _⟩

theorem difference_off (hv : ∀ x, x ∉ Ioo (0:ℝ) a → v x = 0)
    (hd : 0 < d) (x : ℝ) (hx : x ∉ Ioo (0:ℝ) (a+d)) : difference d v x = 0 := by
  have h : v (x-d) = 0 := hv _ (fun h ↦ hx ⟨by linarith [h.1],by linarith [h.2]⟩)
  have h' : v x = 0 := hv _ (fun h ↦ hx ⟨h.1,by linarith [h.2]⟩)
  simp [difference,amplify,slide,h,h']

theorem difference_mass (hv : Both v) (d : ℝ) : (∫ x, difference d v x) = 0 := by
  simp only [difference,amplify,Pi.sub_apply,integral_const_mul,
    integral_sub (slide_both hv d).l1 hv.l1]
  unfold slide
  rw [integral_sub_right_eq_self,sub_self,mul_zero]

theorem difference_centered (hv : Tangent v) (d : ℝ) :
    (∫ x, x*difference d v x) = 0 := by
  have hi := signed_moment hv.l1 hv.off
  have hj : Integrable (fun x ↦ x*slide d v x) := by
    refine ((hi.add (hv.l1.const_mul d)).comp_sub_right d).congr (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.add_apply,slide]
    ring
  have he : (∫ x, x*slide d v x) = ∫ x, x*v x := by
    rw [← integral_add_right_eq_self _ d]
    simp only [slide,add_sub_cancel_right,add_mul,integral_add hi (hv.l1.const_mul d),
      integral_const_mul,hv.zero,mul_zero,add_zero]
  simp only [difference,amplify,Pi.sub_apply,mul_left_comm _ d⁻¹,mul_sub,
    integral_const_mul,integral_sub (hj.const_mul _) (hi.const_mul _),he,sub_self]

theorem difference_hat (hv : Both v) (d t : ℝ) :
    hat (difference d v) t = ((d⁻¹:ℝ):ℂ) * ((wave t d-1)*hat v t) := by
  rw [difference,amplify_hat,hat_sub (slide_both hv d).l1 hv.l1,slide_hat,sub_one_mul]

theorem difference_relation (hv : Both v) (hd : 0 < d) (t : ℝ) :
    hat (difference d v) t = (t:ℂ)*Complex.I * hat (roll d v) t := by
  rw [difference_hat hv,roll_hat hv.l1,← mul_assoc ((t:ℂ)*Complex.I),cell_relation hd,mul_assoc]

theorem difference_norm (hv : Both v) (hd : 0 < d) (t : ℝ) :
    ‖hat (difference d v) t‖ ≤ d⁻¹ * 2 * ‖hat v t‖ := by
  rw [difference_hat hv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),
    norm_mul,← mul_assoc]
  have h : ‖wave t d-1‖ ≤ 2 := (norm_sub_le _ _).trans (by simp;norm_num)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (norm_nonneg _)

end Response

end MathPapers.OneSidedSmoothing
