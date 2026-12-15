module

public import OneSidedSmoothing.CosineMoment
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The radial logarithm of a half-line transform has an exact first-moment integral
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace LogModulus

def radial (r : ℝ) (z : ℂ) := log ‖1-(r:ℂ)*z‖ - log (1-r)

def radialTerm (μ : Measure ℝ) (r : ℝ) (n : ℕ) (t : ℝ) :=
  r^(n+1) / (n+1 : ℝ) * ((1-(charFun μ t ^ (n+1)).re)/t^2)

def radialCost (μ : Measure ℝ) (r t : ℝ) := radial r (charFun μ t) / t^2

variable {μ : Measure ℝ} {a r : ℝ}

theorem log_expansion (z : ℂ) (hz : ‖z‖ ≤ 1) (hr : r ∈ Ioo (0:ℝ) 1) :
    HasSum (fun n : ℕ ↦ r^(n+1) / (n+1 : ℝ) * (z^(n+1)).re) (-log ‖1-(r:ℂ)*z‖) := by
  have hn : ‖(r:ℂ)*z‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr.1]
    exact (mul_le_of_le_one_right hr.1.le hz).trans_lt hr.2
  have hh := (hasSum_nat_add_iff' 1).mpr
    (Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log hn))
  simp only [Finset.sum_range_one,Nat.cast_zero,div_zero,Complex.zero_re,
    sub_zero,Complex.neg_re,Complex.log_re] at hh
  convert hh using 1
  funext n
  rw [mul_pow,← Complex.ofReal_pow,← Complex.ofReal_natCast,Complex.div_ofReal_re,
    Complex.re_ofReal_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem radial_series [IsProbabilityMeasure μ] (hr : r ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    HasSum (fun n ↦ radialTerm μ r n t) (radialCost μ r t) := by
  have h := log_expansion 1 (by simp) hr
  rw [mul_one,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hr.2)] at h
  have hh := (h.sub (log_expansion _ (norm_charFun_le_one (μ := μ) t) hr)).div_const (t^2)
  convert hh using 1
  · funext n
    simp only [radialTerm,Complex.ofReal_one,one_pow,Complex.one_re]
    ring
  · unfold radialCost radial; ring

theorem term_int (h : LawAt μ a) (n : ℕ) :
    IntegrableOn (radialTerm μ r n) (Ioi 0) ∧
    (∫ t in Ioi 0, radialTerm μ r n t) = (a*(π/2)*r) * r^n := by
  obtain ⟨ν,hν,he⟩ := convolution_power h (n+1)
  have he' : radialTerm μ r n = fun t ↦ r^(n+1)/(n+1:ℝ) * realLoss ν t := by
    funext t; simp only [radialTerm,realLoss,he]
  obtain ⟨hi,hj⟩ := realLoss_int hν
  rw [he']
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,hj,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp

theorem term_nonneg [IsProbabilityMeasure μ] (hr : 0 ≤ r) (n : ℕ) (t : ℝ) :
    0 ≤ radialTerm μ r n t := by
  have hh : (charFun μ t ^ (n+1)).re ≤ 1 := (Complex.re_le_norm (charFun μ t ^ (n+1))).trans (by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one t))
  exact mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr hh) (sq_nonneg _))

theorem radial_integral (h : LawAt μ a) (hr : r ∈ Ioo (0:ℝ) 1) :
    (∫ t in Ioi 0, radialCost μ r t) = (a*(π/2)*r) / (1-r) := by
  have := h.1
  have hh : HasSum (fun n ↦ ∫ t in Ioi 0, radialTerm μ r n t) ((a*(π/2)*r)/(1-r)) := by
    simp only [(term_int h _).2,div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hr.1.le hr.2).mul_left _
  have hs : Summable (fun n ↦ ∫ t in Ioi 0, ‖radialTerm μ r n t‖) := by
    simp only [Real.norm_of_nonneg (term_nonneg hr.1.le _ _)]
    exact hh.summable
  rw [← hh.tsum_eq, integral_tsum_of_summable_integral_norm
    (F := radialTerm μ r) (fun n ↦ (term_int h n).1) hs]
  exact integral_congr_ae (ae_of_all _ fun t ↦ (radial_series hr t).tsum_eq.symm)

end LogModulus

end MathPapers.OneSidedSmoothing
