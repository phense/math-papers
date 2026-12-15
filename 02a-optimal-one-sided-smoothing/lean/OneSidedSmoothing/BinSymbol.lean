module

public import OneSidedSmoothing.OddHarmonics

/-!
# Bin averages and the trigonometric polynomial of a length law
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


open Finset

def bins (N : ℕ) (c f : ℕ → ℝ) : ℝ :=
  ∑ j ∈ range (N+1), c j * ∑ i ∈ range j, f i

def symbol (N : ℕ) (c : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ j ∈ range (N+1), (c j:ℂ) * ∑ i ∈ range j, wave t i

variable {N : ℕ} {c : ℕ → ℝ}

theorem Weights.bins_le (hc : Weights N c) {f g : ℕ → ℝ}
    (h : ∀ i < N, f i ≤ g i) : bins N c f ≤ bins N c g := by
  refine sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (sum_le_sum fun i hi ↦ h i ?_) (hc.nn _)
  exact (mem_range.mp hi).trans_le (Nat.le_of_lt_succ (mem_range.mp hj))

theorem bins_affine (N : ℕ) (c : ℕ → ℝ) (a b : ℝ) :
    bins N c (fun i ↦ a+b*(i+1/2)) = mean N c*a + second N c*b/2 := by
  have he (j : ℕ) : ∑ i ∈ range j, (a+b*(i+1/2)) = j*a + (j:ℝ)^2*b/2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ,ih]
      push_cast
      ring
  unfold bins mean second
  simp only [he,sum_mul,sum_div,← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

theorem bins_integral {f : ℕ → ℝ → ℝ} (hf : ∀ i, IntegrableOn (f i) (Ioc 0 π))
    (N : ℕ) (c : ℕ → ℝ) :
    IntegrableOn (fun t ↦ bins N c (fun i ↦ f i t)) (Ioc 0 π) ∧
    (∫ t in Ioc 0 π, bins N c (fun i ↦ f i t)) =
      bins N c (fun i ↦ ∫ t in Ioc 0 π, f i t) := by
  have hi (j : ℕ) : IntegrableOn (fun t ↦ c j * ∑ i ∈ range j, f i t) (Ioc 0 π) :=
    (integrable_finsetSum _ (fun i _ ↦ hf i)).const_mul _
  refine ⟨integrable_finsetSum _ (fun j _ ↦ hi j),?_⟩
  unfold bins
  rw [integral_finsetSum _ (fun j _ ↦ hi j)]
  apply sum_congr rfl
  intro j _
  rw [integral_const_mul,integral_finsetSum _ (fun i _ ↦ hf i)]

theorem wave_cos (t x : ℝ) : (wave t x).re = cos (x*t) := by
  rw [wave,← Complex.ofReal_mul,Complex.exp_ofReal_mul_I_re,mul_comm]

theorem symbol_cont (N : ℕ) (c : ℕ → ℝ) : Continuous (symbol N c) := by
  unfold symbol wave
  fun_prop

theorem Weights.symbol_le (hc : Weights N c) (t : ℝ) :
    ‖symbol N c t‖ ≤ mean N c := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hc.nn j)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (hc.nn _)
  simp

theorem symbol_re (N : ℕ) (c : ℕ → ℝ) (z : ℂ) (t : ℝ) :
    bins N c (fun i ↦ 1-(wave t i*z).re) = mean N c - (symbol N c t*z).re := by
  simp only [bins,mean,symbol,sum_mul,mul_assoc,Complex.re_sum,Complex.re_ofReal_mul,
    sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,mul_sub]

theorem symbol_conj (N : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    symbol N c (-t) = conj (symbol N c t) := by
  simp [symbol,wave_conj]

theorem Weights.symbol_defect (hc : Weights N c) (t : ℝ) :
    defect (grid N c) t = (1-wave t 1)*symbol N c t := by
  have he (j : ℕ) : (1-wave t 1)*(∑ i ∈ range j, wave t i) = 1-wave t j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ,mul_add,ih,Nat.cast_succ,wave_add]
      ring
  rw [defect,hc.char,symbol,mul_sum]
  conv_lhs => lhs; rw [← Complex.ofReal_one,← hc.mass,Complex.ofReal_sum]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [mul_left_comm,he]
  ring

def reduction (N : ℕ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  (mean N c - ‖symbol N c t‖)/(2*sin (t/2))

theorem Weights.reduction_integrable (hc : Weights N c) :
    IntegrableOn (reduction N c) (Ioc 0 π) := by
  have hi := (bins_integral (fun i ↦ (loss_integral i).1) N c).1
  refine hi.mono' ?_ ?_
  · unfold reduction
    exact ((continuous_const.sub (symbol_cont N c).norm).measurable.div
      (by fun_prop)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have he : bins N c (fun i ↦ loss i t) = (mean N c - (symbol N c t).re)/(2*sin (t/2)) := by
    simpa only [bins,mul_one,loss,wave_cos,sum_div,mul_div_assoc] using
      congrArg (fun x ↦ x / (2*sin (t/2))) (symbol_re N c 1 t)
  rw [he,Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ reduction N c t from div_nonneg (sub_nonneg.mpr (hc.symbol_le t)) (half_pos ht).le)]
  exact div_le_div_of_nonneg_right (sub_le_sub_left (Complex.re_le_norm _) _) (half_pos ht).le

end Histogram

end MathPapers.OneSidedSmoothing
