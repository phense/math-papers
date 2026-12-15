module

public import OneSidedSmoothing.LogEquality
public import OneSidedSmoothing.TailLaw

/-!
# Size biasing and the second moment of a window
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace LogModulus

variable {p : ℝ → ℝ}

theorem power_int (hp : Window p) (j : ℕ) : Integrable (fun x ↦ x^j) (law p) := by
  have := hp.prob
  refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
  filter_upwards [hp.support] with x hx
  rw [norm_pow,Real.norm_eq_abs,abs_of_pos hx.1]
  exact pow_le_one₀ hx.1.le hx.2.le

theorem second_moment (hp : Window p) :
    (∫ x, x^2 ∂law p) = 2*first p*first (smooth p) := by
  have he : first (smooth p) =
      ((∫ x, x^2 ∂law p) / 2) / first p := by
    rw [← hp.at_first.surv_moment (power_int hp 2),← integral_div]
    simp only [first,smooth,mul_div_assoc]
  rw [he]
  have := hp.first_pos
  field_simp

theorem cubic_moment (hp : Window p) :
    4*first p*first (smooth p)^2 ≤ ∫ x, x^3 ∂law p := by
  let m := first (smooth p)
  have hi : Integrable (fun x ↦ x) (law p) := hp.at_first.2.2.1
  have hh := integral_mono_ae (((power_int hp 2).const_mul (4*m)).sub (hi.const_mul (4*m^2)))
    (power_int hp 3) (hp.support.mono fun x hx ↦ by
      change 4*m*x^2 - 4*m^2*x ≤ x^3
      linarith only [mul_nonneg hx.1.le (sq_nonneg (x-2*m))])
  simp only [Pi.sub_apply,integral_sub ((power_int hp 2).const_mul _) (hi.const_mul _),
    integral_const_mul,second_moment hp,m] at hh
  rw [integral_const_mul _ (fun x : ℝ ↦ x),hp.at_first.2.2.2] at hh
  linarith

end LogModulus

end MathPapers.OneSidedSmoothing
