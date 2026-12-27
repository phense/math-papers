-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.PrefixPolynomial
public import TauCeti.Probability.Distributions.Cauchy.Basic
import Mathlib.Tactic

/-!
# The Cauchy mean of two Dirichlet monomials

Use the characteristic function at the logarithmic frequency difference.
The ordered half of the kernel has a monotone factor in the smaller index.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment.Prefix
open MeasureTheory ProbabilityTheory
open scoped NNReal ComplexConjugate

variable {a : ℕ → ℝ} {m n : ℕ} {σ : ℝ} {R : ℝ≥0}

def cross (a : ℕ → ℝ) (σ : ℝ) (m n : ℕ) (t : ℝ) :=
  term a m (line σ t) * conj (term a n (line σ t))

theorem cross_formula (a : ℕ → ℝ) (σ : ℝ) (hm : 0 < m) (hn : 0 < n) (t : ℝ) :
    cross a σ m n t =
      ((a m * (m:ℝ)^(-σ) * (a n * (n:ℝ)^(-σ)) : ℝ) : ℂ) *
        Complex.exp (((Real.log n - Real.log m : ℝ) : ℂ) * t * Complex.I) := by
  rw [cross,term_eq _ hm,term_eq _ hn,map_mul,Complex.conj_ofReal,← Complex.exp_conj]
  simp only [map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_sub]
  rw [mul_mul_mul_comm,← Complex.exp_add,← Complex.ofReal_mul]
  congr 2
  ring

theorem cross_integrable (a : ℕ → ℝ) (σ : ℝ) (hm : 0 < m) (hn : 0 < n) (R : ℝ≥0) :
    Integrable (cross a σ m n) (cauchyMeasure 0 R) := by
  have hc : Continuous (cross a σ m n) := by
    simp_rw [funext (cross_formula a σ hm hn)]
    fun_prop
  refine (integrable_const (μ := cauchyMeasure 0 R)
    (|a m| * (m:ℝ)^(-σ) * (|a n| * (n:ℝ)^(-σ)))).mono' hc.aestronglyMeasurable ?_
  filter_upwards with t
  simp only [cross,norm_mul,RCLike.norm_conj,term_norm _ hm,term_norm _ hn,line_re,le_refl]

private theorem cross_weight (hm : 0 < m) (hmn : m ≤ n) (σ R : ℝ) :
    (m:ℝ)^(-σ) * (n:ℝ)^(-σ) * Real.exp (-(R*|Real.log n - Real.log m|)) =
      (n:ℝ)^(-(2*σ)) * (m:ℝ)^(R-σ) / (n:ℝ)^(R-σ) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (0:ℝ) < n := by exact_mod_cast hm.trans_le hmn
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hm' (by exact_mod_cast hmn))),
    Real.rpow_def_of_pos hm',Real.rpow_def_of_pos hn',Real.rpow_def_of_pos hn',
    Real.rpow_def_of_pos hm',Real.rpow_def_of_pos hn',
    ← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_sub]
  congr 1
  ring

theorem cross_integral (a : ℕ → ℝ) (σ : ℝ) (hm : 0 < m) (hmn : m ≤ n) (hR : R ≠ 0) :
    (∫ t, (cross a σ m n t).re ∂cauchyMeasure 0 R) =
      a n * (n:ℝ)^(-(2*σ)) * (a m * (m:ℝ)^((R:ℝ)-σ)) / (n:ℝ)^((R:ℝ)-σ) := by
  have hn := hm.trans_le hmn
  have hi := integral_re (cross_integrable a σ hm hn R)
  simp only [RCLike.re_to_complex] at hi
  rw [hi, TauCeti.Probability.integral_cauchyMeasure_eq 0 hR]
  simp_rw [cross_formula a σ hm hn, Complex.real_smul]
  let b := ((a m * (m:ℝ)^(-σ) * (a n * (n:ℝ)^(-σ)) : ℝ) : ℂ)
  have he (t : ℝ) : (cauchyPDFReal 0 R t : ℂ) *
      (b * Complex.exp (((Real.log n - Real.log m : ℝ) : ℂ) * t * Complex.I)) =
      b * (Complex.exp (((Real.log n - Real.log m : ℝ) : ℂ) * t * Complex.I) *
        (cauchyPDFReal 0 R t : ℂ)) := by ring
  unfold b at he
  simp_rw [he]
  rw [integral_const_mul,
    TauCeti.Probability.integral_exp_mul_I_mul_cauchyPDFReal_zero_loc hR]
  rw [← Complex.ofReal_mul,Complex.ofReal_re]
  linear_combination a m * a n * cross_weight hm hmn σ (R:ℝ)

end FareyFourthMoment.Prefix
