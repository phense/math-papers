module

public import OneSidedSmoothing.Tangent
public import Mathlib.Analysis.Convolution

/-!
# Correlation in physical space and in angular frequency
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Band

def corr (p v : ℝ → ℝ) (x : ℝ) := ∫ y, p (-y) * v (x-y)

variable {p v w : ℝ → ℝ}

theorem corr_eq (p v : ℝ → ℝ) (x : ℝ) :
    corr p v x = ∫ y, p y * v (x+y) := by
  rw [corr,← integral_neg_eq_self _ volume]
  simp only [neg_neg,sub_neg_eq_add]

theorem corr_product (hp : Integrable p) (hv : Integrable v) :
    Integrable (fun z : ℝ × ℝ ↦ p (-z.2) * v (z.1-z.2)) (volume.prod volume) :=
  hp.comp_neg.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hv

theorem corr_integrable (hp : Integrable p) (hv : Integrable v) :
    Integrable (corr p v) :=
  (corr_product hp hv).integral_prod_left

theorem corr_section (hp : Both p) (hv : Both v) (x : ℝ) :
    Integrable (fun y ↦ p (-y) * v (x-y)) := by
  simpa only [zero_sub] using!
    (hp.reflect 0).l2.integrable_mul (hv.reflect x).l2

theorem corr_both (hp : Both p) (hv : Both v) :
    Both (corr p v) := by
  have hi := corr_integrable hp.l1 hv.l1
  refine ⟨hi,(memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr ?_⟩
  have hb (x : ℝ) : |corr p v x| ≤ squareMass p + squareMass v := by
    refine le_trans abs_integral_le_integral_abs ?_
    have hl := hp.l2.integrable_sq.comp_neg
    have hr := hv.l2.integrable_sq.comp_sub_left x
    have hh := integral_mono (corr_section hp hv x).abs (hl.add hr) (fun y ↦ by
      change |p (-y) * v (x-y)| ≤ p (-y)^2 + v (x-y)^2
      rw [abs_mul]
      nlinarith [sq_nonneg (|p (-y)|-|v (x-y)|),sq_abs (p (-y)),sq_abs (v (x-y))])
    simpa only [Pi.add_apply,integral_add hl hr,
      integral_neg_eq_self (fun t ↦ p t ^ 2),integral_sub_left_eq_self (fun t ↦ v t ^ 2),squareMass] using hh
  simp only [sq]
  exact hi.mul_bdd hi.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs]
    exact hb x)

theorem corr_hat (hp : Integrable p) (hv : Integrable v) (t : ℝ) :
    hat (corr p v) t = conj (hat p t) * hat v t := by
  let G (x y : ℝ) := wave t x * (p (-y) * v (x-y) : ℝ)
  have hg : Integrable (Function.uncurry G) (volume.prod volume) :=
    (corr_product hp hv).ofReal.bdd_mul
      (show AEStronglyMeasurable (fun z : ℝ × ℝ ↦ wave t z.1) _ by unfold wave; fun_prop)
      (ae_of_all _ fun z ↦ (wave_norm t z.1).le)
  have he (y : ℝ) : (∫ x, G x y) = wave t y * p (-y) * hat v t := by
    rw [← integral_add_right_eq_self _ y,hat,← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [G]
    rw [wave_add,add_sub_cancel_right,Complex.ofReal_mul]
    ring
  have ht : (∫ y, wave t y * p (-y)) = conj (hat p t) := by
    simpa only [zero_sub,wave_zero,one_mul] using! hat_reflect p 0 t
  have hb (x : ℝ) : wave t x * corr p v x = ∫ y, G x y := by
    unfold G corr
    rw [integral_const_mul]
    exact congrArg (wave t x * ·) (integral_ofReal (𝕜 := ℂ)).symm
  rw [hat]
  simp only [hb]
  change (∫ x, ∫ y, G x y) = _
  rw [integral_integral_swap hg]
  simp only [he,integral_mul_const,ht]

end Band

end MathPapers.OneSidedSmoothing
