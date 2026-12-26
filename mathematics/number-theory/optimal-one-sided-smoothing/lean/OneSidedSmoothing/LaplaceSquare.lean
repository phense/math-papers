module

public import OneSidedSmoothing.Resolvent
public import OneSidedSmoothing.Correlation

/-!
# A positive Laplace square from a causal Fourier transform
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open Prime

open HalfLog (impulse impulse_transform impulse_both)
open Band (corr corr_both corr_eq corr_hat)

variable {v : ℝ → ℝ} {a x : ℝ}

def evenExp (a : ℝ) := impulse a + fun x ↦ impulse a (0-x)
def laplace (v : ℝ → ℝ) (a : ℝ) := ∫ x, v x * impulse a x

theorem evenExp_both (ha : 0 < a) : Both (evenExp a) := by
  have h := impulse_both ha
  have h' := h.reflect 0
  exact ⟨h.l1.add h'.l1,h.l2.add h'.l2⟩

theorem evenExp_hat (ha : 0 < a) (t : ℝ) :
    hat (evenExp a) t = ((2*a/(a^2+t^2):ℝ):ℂ) := by
  have hh : hat (evenExp a) t = hat (impulse a) t + hat (fun y ↦ impulse a (0-y)) t := by
    simp only [hat,evenExp,Pi.add_apply,Complex.ofReal_add,mul_add]
    exact integral_add (integrable_wave_mul (impulse_both ha).l1.ofReal _)
      (integrable_wave_mul ((impulse_both ha).reflect 0).l1.ofReal _)
  rw [hh,hat_reflect,wave_zero,one_mul,impulse_transform ha]
  apply Complex.ext
  · rw [Complex.add_re,Complex.conj_re,Complex.div_re,Complex.ofReal_re]
    simp only [Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,sub_zero,add_zero,
    mul_one,zero_sub,Complex.normSq_apply,Complex.one_re,Complex.one_im,zero_mul,one_mul]
    ring
  · rw [Complex.add_im,Complex.conj_im,add_neg_cancel,Complex.ofReal_im]

theorem corr_exp (hs : ∀ x ≤ 0, v x = 0) (hx : 0 < x) (a : ℝ) :
    corr (evenExp a) v (0-x) = impulse a x * laplace v a := by
  rw [corr_eq,← integral_add_right_eq_self _ x,laplace,← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [show 0-x+(y+x) = y by abel]
  rcases le_or_gt y 0 with hy|hy
  · simp [hs _ hy]
  simp only [evenExp,Pi.add_apply,impulse,indicator_of_mem (mem_Ioi.mpr hx),
    indicator_of_mem (mem_Ioi.mpr hy),indicator_of_mem (mem_Ioi.mpr (add_pos hy hx)),
    indicator_of_notMem (notMem_Ioi.mpr (by linarith : 0-(y+x) ≤ 0)),
    add_zero,mul_add,exp_add]
  ring

theorem poisson_square (hv : Both v) (hs : ∀ x ≤ 0, v x = 0) (ha : 0 < a) :
    Integrable (fun t ↦ 2*a/(a^2+t^2) * (hat v t * hat v t).re) ∧
    (∫ t, 2*a/(a^2+t^2) * (hat v t * hat v t).re) = 2*π * (laplace v a)^2 := by
  have hw := corr_both (evenExp_both ha) hv
  have hi : Integrable (fun t ↦ hat v t * hat (corr (evenExp a) v) t) :=
    hv.hat_two.integrable_mul hw.hat_two
  have he (t : ℝ) : 2*a/(a^2+t^2) * (hat v t * hat v t).re =
      (hat v t * hat (corr (evenExp a) v) t).re := by
    rw [corr_hat (evenExp_both ha).l1 hv.l1,evenExp_hat ha,Complex.conj_ofReal,
      mul_left_comm,Complex.re_ofReal_mul]
  simp only [he]
  refine ⟨hi.re,?_⟩
  have hh := hv.hat_convolution hw 0
  have hx (x : ℝ) :
      v x * corr (evenExp a) v (0-x) = v x * impulse a x * laplace v a := by
    rcases le_or_gt x 0 with h|h
    · simp [hs _ h]
    rw [corr_exp hs h,mul_assoc]
  simp only [wave_zero,one_mul,hx,integral_mul_const] at hh
  refine Eq.trans (integral_re hi) ?_
  rw [hh,← Complex.ofReal_mul,sq]
  rfl

end Response

end MathPapers.OneSidedSmoothing
