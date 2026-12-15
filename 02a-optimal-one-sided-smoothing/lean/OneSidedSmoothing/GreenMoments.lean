module

public import OneSidedSmoothing.ResponseGreen

/-!
# The first variation of the Green kernel
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

open Regularity (box box_both)

variable {x y t : ℝ}

theorem green_jet (hx : 0 < x) : Integrable (jetWeight (green x)) := by
  have hh := flat_window.toBoth.sub (flat_window.toBoth.stretch hx)
  refine (hh.hat_two.norm.integrable_sq.const_mul (x^2)).congr (ae_of_all _ fun t ↦ ?_)
  have he := congrArg (fun z : ℂ ↦ ‖z‖^2) (green_transform hx t)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,
    mul_one,mul_pow,sq_abs] at he
  simp only [jetWeight,hat_sub flat_window.l1 (flat_window.toBoth.stretch hx).l1,
    hat_stretch hx,he]

end Response

end MathPapers.OneSidedSmoothing
