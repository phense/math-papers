module

public import OneSidedSmoothing.CosineTest

/-!
# A Laurent polynomial dual with an integrated autocorrelation penalty
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


open Trial

def correlate (b : ℤ) (l : Vec) : Vec := multiply b l (0::l.reverse)

def fee (b : ℤ) (l : Vec) := negative (correlate b l)

variable {l : Vec} {b : ℤ} {N : ℕ} {c : ℕ → ℝ} {a : ℝ}

theorem size_reverse (l : Vec) : size l.reverse = size l := by
  have he (k j : Vec) : size (k ++ j) = size k + size j := by
    induction k with
    | nil => simp [size]
    | cons x k ih => rw [List.cons_append,size,size,ih,add_assoc]
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.reverse_cons,he,ih,size,add_comm]

theorem correlation (h : 2*(size l * size l) < b) (t : ℝ) :
    poly (correlate b l) t = (↑(‖poly l t‖^2):ℂ) * wave t l.length := by
  have hh : 2*(size l * size (0::l.reverse)) < b := by simpa [size,size_reverse]
  rw [correlate,poly_mul _ _ _ hh,poly_reverse,mul_left_comm,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,mul_comm]

theorem total_correlation (h : 2*(size l * size l) < b) :
    total (correlate b l) = total l ^ 2 := by
  have he := correlation h 0
  rw [poly_zero,poly_zero,← Complex.ofReal_intCast (total l),Complex.norm_real,Real.norm_eq_abs,sq_abs,
    show wave 0 l.length = 1 by simp [wave],mul_one] at he
  exact_mod_cast he

theorem cosine_nn {l : Vec} (hl : ∀ x ∈ l, 0 ≤ x) (m : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 π) :
    0 ≤ cosine l m t := dot_nn _ _ hl fun _ _ ↦ loss_nonneg _ ht

theorem fee_bound (h : 2*(size l * size l) < b) {t : ℝ} (ht : t ∈ Ioc 0 π) :
    ‖poly l t‖^2 - (total l:ℝ)^2 ≤ cosine (fee b l) l.length t * (2*sin (t/2)) := by
  have hh : -cosine (correlate b l) l.length t ≤ cosine (fee b l) l.length t :=
    dot_negative _ _ (fun i ↦ loss_nonneg _ ht)
  rw [cosine_value,total_correlation h,correlation h,mul_assoc,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,wave_norm,one_pow,Complex.ofReal_one,mul_one,Complex.ofReal_re,
    Int.cast_pow,← neg_div,neg_sub] at hh
  exact (div_le_iff₀ (half_pos ht)).mp hh

private theorem scalar_dual {y z : ℂ} {M d r : ℝ} (hM : 0 < M) (hy : ‖y‖ ≤ d)
    (hr : 0 ≤ r) (hz : ‖z‖^2 - M^2 ≤ r) :
    (y*z).re - M * ‖y‖ ≤ d/(2*M)*r := by
  have he := Complex.re_le_norm (y*z)
  rw [norm_mul] at he
  have hh : ‖z‖ - M ≤ r/(2*M) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (‖z‖-M)]
  calc
    _ ≤ ‖y‖ * (‖z‖ - M) := by linarith
    _ ≤ d * (r/(2*M)) := by
      exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hy (by positivity))
    _ = _ := by ring

theorem cosine_shift (l : Vec) (m i : ℕ) (t : ℝ) :
    cosine l (i+m) t =
      (total l - (wave t i * (wave t m * conj (poly l t))).re)/(2*sin (t/2)) := by
  rw [cosine_value,Nat.cast_add,wave_add,← mul_assoc,← Complex.conj_re
    (poly l t * conj (wave t i * wave t m)),map_mul,starRingEnd_self_apply,mul_comm]

theorem bins_cosine (l : Vec) (m N : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    bins N c (fun i ↦ cosine l (i+m) t) =
      (mean N c * total l - (symbol N c t * (wave t m * conj (poly l t))).re)/(2*sin (t/2)) := by
  simp only [cosine_shift,bins,symbol,mean,Finset.sum_mul,mul_assoc,Complex.re_sum,
    Complex.re_ofReal_mul,← Finset.sum_div,Finset.sum_sub_distrib,← mul_div_assoc,mul_sub,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul]

theorem Weights.dual_pointwise (hc : Weights N c) (hM : 0 < (total l:ℝ))
    (h : 2*(size l * size l) < b) (m : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 π) :
    total l * reduction N c t ≤ bins N c (fun i ↦ cosine l (i+m) t) +
      mean N c / (2 * total l) * cosine (fee b l) l.length t := by
  have hp := half_pos ht
  have ha := cosine_nn (negative_nn (correlate b l)) l.length ht
  have hz : ‖wave t m * conj (poly l t)‖^2 - (total l:ℝ)^2 ≤
      cosine (fee b l) l.length t * (2*sin (t/2)) := by
    simpa only [norm_mul,wave_norm,one_mul,Complex.norm_conj] using fee_bound h ht
  have hh := scalar_dual hM (hc.symbol_le t) (mul_nonneg ha hp.le) hz
  rw [bins_cosine,reduction,← mul_div_assoc,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  unfold fee
  linarith only [hh]

end Histogram

end MathPapers.OneSidedSmoothing
