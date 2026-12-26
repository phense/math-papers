module

public import OneSidedSmoothing.RayInput

/-!
# A quadratic approximation with a uniform cubic remainder on the whole plane
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Causal

theorem phase_identity (z : ℂ) :
    2*Cubic.remainder z (phase z) =
      (1-phase z)*conj (1-phase z)+(1-phase z)*conj z-conj (1-phase z)*z := by
  have he := phase_norming z
  have hh := congrArg (conj : ℂ → ℂ) he
  rw [map_mul,map_sub,map_one,starRingEnd_self_apply,Complex.conj_ofReal] at hh
  have hn := Complex.mul_conj (phase z)
  rw [Complex.normSq_eq_norm_sq,phase_norm,one_pow,Complex.ofReal_one] at hn
  rw [Cubic.remainder,map_sub,map_one]
  linear_combination -hn + he - hh

end Causal

end MathPapers.OneSidedSmoothing
