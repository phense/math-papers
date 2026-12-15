module

public import OneSidedSmoothing.BinRounding

/-!
# Cost of a fixed-mass rounding of the integer lengths
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


open Trial Finset

theorem mean_scale (n : ℕ) (u : ℕ → ℝ) (r : ℝ) :
    mean n (fun j ↦ r * u j) = r * mean n u := by simp [mean,mul_sum,mul_assoc]

theorem second_scale (n : ℕ) (u : ℕ → ℝ) (r : ℝ) :
    second n (fun j ↦ r * u j) = r * second n u := by simp [second,mul_sum,mul_assoc]

theorem symbol_scale (n : ℕ) (u : ℕ → ℝ) (r t : ℝ) :
    symbol n (fun j ↦ r * u j) t = r * symbol n u t := by
  simp [symbol,mul_sum,mul_assoc]

theorem counts_eq (l : Vec) (hp : 0 < (total l:ℝ)) :
    counts l = fun j ↦ total l * probabilities l j := by
  ext
  rw [counts,probabilities,mul_div_cancel₀ _ hp.ne']

theorem counts_second (l : Vec) (hp : 0 < (total l:ℝ)) :
    second l.length (counts l) = 2*total (tails (tails l)) - (total (tails l):ℝ) := by
  rw [counts_eq _ hp,second_scale,second_tails _ hp]

theorem counts_symbol (l : Vec) (hp : 0 < (total l:ℝ)) (t : ℝ) :
    symbol l.length (counts l) t = poly (tails l) t := by
  rw [counts_eq _ hp,symbol_scale,Complex.ofReal_intCast,symbol_tails _ hp]

variable {n : ℕ} {u v : ℕ → ℝ}

theorem second_shrinks (hm : mean n u = mean n v)
    (h : ∀ j ≤ n, 2 ≤ j → v j ≤ u j) : second n v ≤ second n u := by
  suffices hh : second n v - mean n v ≤ second n u - mean n u by linarith
  rw [second,mean,second,mean,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_le_sum
  intro j hj
  rw [← mul_sub,← mul_sub]
  rcases Nat.lt_or_ge j 2 with he|he
  · interval_cases j <;> simp
  · refine mul_le_mul_of_nonneg_right (h j (by have := Finset.mem_range.mp hj; omega) he) ?_
    have : (2:ℝ) ≤ j := by exact_mod_cast he
    nlinarith

theorem step_wave (t : ℝ) (j : ℕ) : ‖wave t j - 1‖ ≤ j*‖1-wave t 1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ,wave_add,add_mul,one_mul]
    calc
      _ = ‖(wave t j-1)*wave t 1+(wave t 1-1)‖ := by congr 1; ring
      _ ≤ ‖(wave t j-1)*wave t 1‖ + ‖wave t 1-1‖ := norm_add_le _ _
      _ ≤ _ := by rw [norm_mul,wave_norm,mul_one,norm_sub_rev (wave t 1)]; gcongr

theorem center (n : ℕ) (u : ℕ → ℝ) (t : ℝ) :
    symbol n u t - (mean n u:ℂ) =
    ∑ j ∈ range (n+1), (u j:ℂ)*∑ i ∈ range j, (wave t i-1) := by
  simp [symbol,mean,sum_sub_distrib,mul_sub]

theorem counts_error (hm : mean n u = mean n v)
    (h : ∀ j ≤ n, 2 ≤ j → 0 ≤ u j - v j ∧ u j - v j ≤ 1) (t : ℝ) :
    ‖symbol n u t - symbol n v t‖ ≤ (n:ℝ)^3 * ‖1-wave t 1‖ := by
  let w := ‖1-wave t 1‖
  have he : symbol n u t - symbol n v t =
      ∑ j ∈ range n, ((u (j+1)-v (j+1):ℝ):ℂ)*∑ i ∈ range (j+1), (wave t i-1) := by
    have hh := center n u t
    rw [hm] at hh
    conv_lhs => rw [← sub_sub_sub_cancel_right _ _ (mean n v:ℂ),hh,center]
    rw [← sum_sub_distrib,sum_range_succ']
    simp only [range_zero,sum_empty,mul_zero,sub_zero,add_zero,Complex.ofReal_sub,sub_mul]
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ range n, (n:ℝ)*(n*w) := by
      apply sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      by_cases hj0 : j = 0
      · simp [hj0]
        unfold w
        positivity
      have hc := h (j+1) hj' (by omega)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.1]
      refine (mul_le_of_le_one_left (norm_nonneg _) hc.2).trans ((norm_sum_le _ _).trans ?_)
      calc
        _ ≤ ∑ _i ∈ range (j+1), (n:ℝ)*w := by
          refine sum_le_sum fun i hi ↦ (step_wave _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast
            (show i ≤ n by have := Finset.mem_range.mp hi; omega)) (norm_nonneg _)
        _ ≤ _ := by
          rw [sum_const,card_range,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj') (by unfold w; positivity)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; unfold w; ring

end Histogram

end MathPapers.OneSidedSmoothing
