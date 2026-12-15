module

public import OneSidedSmoothing.ProfileTower

/-!
# A uniform Taylor remainder including both endpoints of the cell
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Entire

open Regularity Response

variable {M D x : ℝ} {g : Profiles}

def polynomial (g : Profiles) (i n : ℕ) (x : ℝ) :=
  ∑ j ∈ Finset.range n, g (i+j) 0 / (j.factorial:ℝ) * x^j

theorem poly_continuous (g : Profiles) (i n : ℕ) : Continuous (polynomial g i n) := by
  unfold polynomial
  fun_prop

theorem integrate_term (c x : ℝ) (j : ℕ) :
    (∫ y in (0:ℝ)..x, c / (j.factorial:ℝ) * y^j) =
      c / ((j+1).factorial:ℝ) * x^(j+1) := by
  rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (Nat.succ_ne_zero _),
    sub_zero,Nat.factorial_succ]
  push_cast
  field_simp

theorem polynomial_step (g : Profiles) (i n : ℕ) (x : ℝ) :
    polynomial g i (n+1) x = g i 0 + ∫ y in (0:ℝ)..x, polynomial g (i+1) n y := by
  unfold polynomial
  rw [Finset.sum_range_succ',intervalIntegral.integral_finsetSum
    (by intro j _; exact (by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp only [Nat.add_zero,Nat.factorial_zero,Nat.cast_one,div_one,pow_zero,mul_one,integrate_term]
  rw [add_comm]
  exact congrArg (g i 0 + ·) (Finset.sum_congr rfl fun j _ ↦ by
    rw [show i+(j+1)=i+1+j by omega])

theorem Tower.error (h : Tower g M D) (hx : x ∈ Icc (0:ℝ) 1) (i n : ℕ) :
    |g i x - polynomial g i n x| ≤ M * D^(i+n) / (n.factorial:ℝ) * x^n := by
  induction n generalizing i x with
  | zero => simpa [polynomial] using h.growth i x hx
  | succ n ih =>
    rw [polynomial_step,h.primitive i x hx,add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub ((h.continuous _).intervalIntegrable _ _)
        ((poly_continuous _ _ _).intervalIntegrable _ _),
      show i+(n+1) = i+1+n by omega,← integrate_term]
    refine (intervalIntegral.abs_integral_le_integral_abs hx.1).trans
      (intervalIntegral.integral_mono_on hx.1
        (((h.continuous _).sub (poly_continuous _ _ _)).abs.intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _) fun y hy ↦ ?_)
    exact ih ⟨hy.1,hy.2.trans hx.2⟩ _

theorem Tower.limit (h : Tower g M D) (hx : x ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n ↦ polynomial g 0 n x) atTop (𝓝 (g 0 x)) := by
  have hh := ((Real.summable_pow_div_factorial (D*x)).mul_left M).tendsto_atTop_zero
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hh
  rw [Real.norm_eq_abs,abs_sub_comm]
  simpa only [zero_add,mul_pow,div_mul_eq_mul_div,← mul_div_assoc,mul_assoc]
    using h.error hx 0 n

end Entire

end MathPapers.OneSidedSmoothing
