module

public import OneSidedSmoothing.OddTable

/-!
# Integer length weights and descending primal histograms
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


open Trial Finset

def tails : Vec → Vec
  | [] => []
  | x::l => total (x::l) :: tails l

def probabilities (l : Vec) (j : ℕ) : ℝ := entry (0::l) j / (total l:ℝ)

variable (l : Vec) (f : ℕ → ℝ)

theorem dot_sum :
    dot l f = ∑ j ∈ range l.length, (entry l j:ℝ) * f j := by
  induction l generalizing f with
  | nil => simp [dot]
  | cons x l ih =>
    rw [dot,List.length_cons,sum_range_succ',ih,add_comm]
    simp [entry]

theorem dot_tails :
    dot (tails l) f = dot l (fun j ↦ ∑ i ∈ range (j+1), f i) := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [tails,dot,dot,total,Int.cast_add,ih,sum_range_one]
    have he (j : ℕ) : ∑ i ∈ range (j+1+1), f i = (∑ i ∈ range (j+1), f (i+1)) + f 0 :=
      sum_range_succ' _ _
    simp only [he]
    rw [dot_add,dot_const]
    ring

theorem dot_length :
    dot l (fun j ↦ (j:ℝ)+1) = total (tails l) := by
  simpa [dot_const] using (dot_tails l (fun _ ↦ 1)).symm

theorem dot_time :
    dot l (fun j ↦ (j:ℝ)+1/2) = total (tails l) - (total l:ℝ)/2 := by
  have he (j : ℕ) : (j:ℝ)+1/2 = ((j:ℝ)+1)-1/2 := by ring
  simp only [he]
  rw [dot_sub,dot_const,dot_length]
  ring

theorem entry_nn (h : ∀ x ∈ l, 0 ≤ x) (i : ℕ) : 0 ≤ entry l i := by
  induction l generalizing i with
  | nil => simp [entry]
  | cons x l ih =>
    cases i with
    | zero => simpa [entry] using h x (by simp)
    | succ i =>
      rw [entry,List.getElem?_cons_succ,← entry]
      exact ih (fun y hy ↦ h y (by simp [hy])) i

theorem probabilities_weights (h : ∀ x ∈ l, 0 ≤ x) (hp : 0 < (total l:ℝ)) :
    Weights l.length (probabilities l) := by
  have hn : ∀ x ∈ 0::l, 0 ≤ x := by simpa using h
  refine ⟨fun i ↦ div_nonneg (by exact_mod_cast entry_nn _ hn i) hp.le,?_⟩
  · have hh := dot_sum (0::l) (fun _ ↦ 1)
    rw [dot_const,total,zero_add,List.length_cons,mul_one] at hh
    simp only [mul_one] at hh
    rw [show probabilities l = fun i ↦ entry (0::l) i / (total l:ℝ) from rfl,← sum_div,
      ← hh,div_self hp.ne']

theorem bins_tails (hp : 0 < (total l:ℝ)) :
    total l * bins l.length (probabilities l) f = dot (tails l) f := by
  rw [dot_tails,bins,mul_sum]
  have he (j : ℕ) : (total l:ℝ)*probabilities l j = (entry (0::l) j:ℝ) := by
    rw [probabilities,mul_div_cancel₀ _ hp.ne']
  simp only [← mul_assoc,he]
  rw [← List.length_cons (a := (0:ℤ)),← dot_sum (0::l) (fun j ↦ ∑ i ∈ range j, f i)]
  simp [dot]

theorem mean_tails (hp : 0 < (total l:ℝ)) :
    total l * mean l.length (probabilities l) = total (tails l) := by
  have hh := bins_tails l (fun i ↦ 1+0*(i+1/2)) hp
  rw [bins_affine] at hh
  simpa [dot_const] using hh

theorem second_tails (hp : 0 < (total l:ℝ)) :
    total l * second l.length (probabilities l) =
      2 * total (tails (tails l)) - (total (tails l):ℝ) := by
  have hh := bins_tails l (fun i ↦ 0+1*(i+1/2)) hp
  rw [bins_affine] at hh
  simp only [zero_add,one_mul,mul_zero,mul_one,dot_time] at hh
  linarith

theorem symbol_tails_re (hp : 0 < (total l:ℝ)) (t : ℝ) (z : ℂ) :
    total l * (symbol l.length (probabilities l) t*z).re = (poly (tails l) t*z).re := by
  have hh := bins_tails l (fun i ↦ 1-(wave t i*z).re) hp
  rw [symbol_re,dot_sub,dot_const,dot_real,mul_sub,mean_tails _ hp] at hh
  linarith

theorem symbol_tails (hp : 0 < (total l:ℝ)) (t : ℝ) :
    (total l:ℂ) * symbol l.length (probabilities l) t = poly (tails l) t := by
  rw [← Complex.ofReal_intCast]
  apply Complex.ext
  · simpa only [Complex.re_ofReal_mul,mul_one] using symbol_tails_re l hp t 1
  · simpa only [Complex.im_ofReal_mul,Complex.mul_I_re,mul_neg,neg_inj] using
      symbol_tails_re l hp t Complex.I

theorem poly_bound (h : ∀ x ∈ l, 0 ≤ x) (hp : 0 < (total l:ℝ)) (t : ℝ) :
    ‖poly (tails l) t‖ ≤ total (tails l) := by
  rw [← symbol_tails l hp,← mean_tails l hp,norm_mul,← Complex.ofReal_intCast,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left ((probabilities_weights l h hp).symbol_le _) hp.le

end Histogram

end MathPapers.OneSidedSmoothing
