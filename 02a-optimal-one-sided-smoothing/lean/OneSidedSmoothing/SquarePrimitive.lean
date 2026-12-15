module

public import OneSidedSmoothing.HilbertInverse
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-!
# An L² primitive for the inverse Fourier transform
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Regularity

def box (a b : ℝ) := (Ioc a b).indicator (fun _ ↦ (1:ℝ))

theorem box_both (a b : ℝ) : Both (box a b) := by
  have hi : Integrable (box a b) := (integrableOn_const (by rw [Real.volume_Ioc]; finiteness)
    ).integrable_indicator measurableSet_Ioc
  refine ⟨hi,(memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr ?_⟩
  exact hi.congr (ae_of_all _ fun x ↦ by by_cases h : x ∈ Ioc a b <;> simp [box,h])

theorem box_test (r : ℝ → ℝ) (a b : ℝ) :
    (fun x ↦ r x * box a b x) = (Ioc a b).indicator r := by
  funext x
  by_cases hx : x ∈ Ioc a b <;> simp [box,hx]

theorem interval_of_square {r : ℝ → ℝ} (hr : MemLp r 2) (a b : ℝ) :
    IntervalIntegrable r volume a b := by
  have hh (a b : ℝ) : IntegrableOn r (Ioc a b) := by
    have hi : Integrable (fun x ↦ r x * box a b x) := hr.integrable_mul (box_both a b).l2
    rwa [box_test,integrable_indicator_iff measurableSet_Ioc] at hi
  exact ⟨hh a b,hh b a⟩

theorem box_transform {a b : ℝ} (h : a ≤ b) (t : ℝ) :
    (t:ℂ)*Complex.I * hat (box a b) t = wave t b - wave t a := by
  by_cases ht : t = 0
  · simp [ht,wave]
  have hi : (t:ℂ)*Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast ht) Complex.I_ne_zero
  have he : (fun x ↦ wave t x * (box a b x:ℂ)) =
      (Ioc a b).indicator (fun x : ℝ ↦ Complex.exp (((t:ℂ)*Complex.I)*x)) := by
    funext x
    by_cases hx : x ∈ Ioc a b
    · simp [hx,wave,box]; ring_nf
    simp [hx,box]
  rw [hat,he,integral_indicator measurableSet_Ioc,← intervalIntegral.integral_of_le h,
    integral_exp_mul_complex hi,mul_div_cancel₀ _ hi]
  unfold wave
  ring_nf

def jet (F : ℝ → ℂ) (t : ℝ) := (t:ℂ)*(-Complex.I) * F t

end Regularity

end MathPapers.OneSidedSmoothing
