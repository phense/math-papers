module

public import OneSidedSmoothing.Weights
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Uniform Riemann–von Mangoldt comparison by interpolation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

/-- Bounds on the modulus. The constant may grow with the scale. -/
structure Test (f : ℝ → ℝ) (M : ℝ) : Prop where
  size : 1 ≤ M
  cont : Continuous f
  zero : f 0 = 1
  bound : ∀ t, f t ∈ Icc (0 : ℝ) 1
  lip : ∀ s t, |f s-f t| ≤ M * |s-t|
  decay : ∀ t, 0 < t → f t ≤ M / t

def gridError (f : ℝ → ℝ) (h y : ℝ) :=
  weight y * f (h*scaledOrdinate y) - (1/y) * f (h*y) - (weight y - 1/y)

def gridFactor : ℝ := 3000 * ratioBound^2

variable {f : ℝ → ℝ} {M h y : ℝ}

theorem Test.pos (hf : Test f M) : 0 < M := zero_lt_one.trans_le hf.size

theorem gridFactor_pos : 0 < gridFactor := by
  have := ratioBound_pos
  unfold gridFactor
  positivity

theorem Test.grid_small (hf : Test f M) (hh : 0 < h) (hy : 1 ≤ y) :
    |gridError f h y| ≤ gridFactor * M * h / y := by
  have hy' := zero_lt_one.trans_le hy
  have hm := hf.pos
  have hr := ratioBound_pos
  have he : |f (h*scaledOrdinate y) - f (h*y)| ≤ M * (h*400) := by
    refine (hf.lip _ _).trans (mul_le_mul_of_nonneg_left ?_ hm.le)
    rw [← mul_sub, abs_mul, abs_of_pos hh]
    exact mul_le_mul_of_nonneg_left (scaledOrdinate_close hy) hh.le
  have hd : |f (h*y) - 1| ≤ M * (h*y) := by
    simpa only [hf.zero,sub_zero,abs_of_pos (mul_pos hh hy')] using hf.lip (h*y) 0
  have hu : gridError f h y = weight y * (f (h*scaledOrdinate y) - f (h*y)) +
      (weight y-1/y) * (f (h*y) - 1) := by unfold gridError; ring
  rw [hu]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (weight_pos y)]
  refine (add_le_add (mul_le_mul (weight_upper hy) he (abs_nonneg _) (by positivity))
    (mul_le_mul (weight_error hy) hd (abs_nonneg _) (by positivity))).trans ?_
  have hb : ratioBound ≤ ratioBound^2 := by nlinarith [ratioBound_ge]
  unfold gridFactor
  field_simp
  nlinarith

theorem Test.grid_large (hf : Test f M) (hh : 0 < h) (hh' : h ≤ 1) (hy : 1 ≤ y) :
    |gridError f h y| ≤ gridFactor * M / (h*y^2) := by
  have hy' := zero_lt_one.trans_le hy
  have hm := hf.pos
  have hr := ratioBound_pos
  have ht := scaledOrdinate_pos y
  have he : f (h*scaledOrdinate y) ≤ M * ratioBound / (h*y) := by
    refine (hf.decay _ (mul_pos hh ht)).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (scaledOrdinate_lower hy) (mul_pos hm hh).le]
  have h1 := mul_nonneg (weight_pos y).le (hf.bound (h*scaledOrdinate y)).1
  have h2 := mul_nonneg (one_div_pos.mpr hy').le (hf.bound (h*y)).1
  have hu := abs_sub (weight y * f (h*scaledOrdinate y)) (1/y * f (h*y))
  rw [abs_of_nonneg h1,abs_of_nonneg h2] at hu
  refine (abs_sub _ _).trans ((add_le_add hu (weight_error hy)).trans ?_)
  refine (add_le_add (add_le_add
    (mul_le_mul (weight_upper hy) he (hf.bound _).1 (by positivity))
    (mul_le_mul_of_nonneg_left (hf.decay _ (mul_pos hh hy')) (by positivity))) le_rfl).trans ?_
  have hb : ratioBound ≤ ratioBound^2 := by nlinarith [ratioBound_ge]
  have hr' : 1 ≤ ratioBound^2 := ratioBound_ge.trans hb
  have ha := mul_le_mul_of_nonneg_left (hh'.trans hf.size) hr.le
  unfold gridFactor
  field_simp
  linarith [mul_le_mul_of_nonneg_right hb hm.le, mul_le_mul_of_nonneg_right hr' hm.le]

theorem Test.grid_error (hf : Test f M) (hh : 0 < h) (hh' : h ≤ 1) (hy : 1 ≤ y) :
    |gridError f h y| ≤ (gridFactor * M * h^((3:ℝ)⁻¹)) * y^(-(4/3:ℝ)) := by
  have hm := hf.pos
  have hg := gridFactor_pos
  have hy' := zero_lt_one.trans_le hy
  have ha := hf.grid_small hh hy
  have hb := hf.grid_large hh hh' hy
  have hu := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha 2) hb
    (abs_nonneg _) (sq_nonneg _)
  apply le_of_pow_le_pow_left₀ (show (3:ℕ) ≠ 0 by decide) (by positivity)
  have he : (y ^ (-(4/3:ℝ))) ^ (3:ℕ) = (y^4)⁻¹ := by
    rw [← rpow_mul_natCast hy'.le, show -(4/3:ℝ) * (↑(3:ℕ)) = -(↑(4:ℕ) : ℝ) by norm_num,
      rpow_neg hy'.le, rpow_natCast]
  rw [mul_pow, mul_pow, he, show (h^((3:ℝ)⁻¹))^(3:ℕ) = h from
    rpow_inv_natCast_pow hh.le (by norm_num : (3:ℕ) ≠ 0)]
  rw [pow_succ]
  refine hu.trans_eq ?_
  field_simp

end Prime

end MathPapers.OneSidedSmoothing
