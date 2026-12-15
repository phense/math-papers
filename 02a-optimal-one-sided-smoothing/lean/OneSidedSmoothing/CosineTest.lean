module

public import OneSidedSmoothing.BlockProduct

/-!
# Real Fourier tests with integer coefficients and a frequency shift
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram

open Trial

def gap (i j : ℕ) := i-j + (j-i)

def poly (l : Vec) (t : ℝ) : ℂ := ceval l (wave t 1)

def cosine (l : Vec) (m : ℕ) (t : ℝ) : ℝ :=
  dot l (fun i ↦ loss (gap i m) t)

def debit (l : Vec) (m : ℕ) : ℝ :=
  dot l (fun i ↦ oddSum (gap i m))

variable (l k : Vec) (m : ℕ) (t : ℝ)

theorem poly_cons (x : ℤ) :
    poly (x::l) t = x+wave t 1*poly l t := by rw [poly,ceval,poly]

theorem poly_zero : poly l 0 = total l := by
  induction l with
  | nil => simp [poly,ceval,total]
  | cons x l ih => simp [poly_cons,ih,total,wave]

theorem dot_real (z : ℂ) :
    dot l (fun i ↦ (wave t i*z).re) = (poly l t*z).re := by
  induction l generalizing z with
  | nil => simp [dot,poly,ceval]
  | cons x l ih =>
    rw [dot,poly_cons,add_mul,mul_assoc]
    simp only [Nat.cast_zero,wave_zero,one_mul,Nat.cast_succ,wave_add,mul_assoc]
    rw [ih,mul_left_comm _ (poly l t),Complex.add_re,← Complex.ofReal_intCast,
      Complex.re_ofReal_mul]

theorem poly_real_mul {b : ℤ} (h : 2*(size l * size k) < b) (z : ℂ) :
    (poly (multiply b l k) t*z).re = (poly l t*(poly k t*z)).re := by
  rw [← dot_real,dot_multiply _ _ _ h,← dot_real l t]
  apply dot_congr
  intro i _
  simp only [Nat.cast_add,wave_add,mul_comm (wave t (i:ℝ)),mul_assoc]
  rw [dot_real,mul_left_comm]

theorem poly_mul {b : ℤ} (h : 2*(size l * size k) < b) :
    poly (multiply b l k) t = poly l t * poly k t := by
  apply Complex.ext
  · simpa only [mul_one] using poly_real_mul l k t h 1
  · simpa only [← mul_assoc,Complex.mul_I_re,neg_inj] using poly_real_mul l k t h Complex.I

theorem total_mul {b : ℤ} (h : 2*(size l * size k) < b) :
    total (multiply b l k) = total l * total k := by
  have he := poly_mul l k 0 h
  simp only [poly_zero] at he
  exact_mod_cast he

theorem poly_concat :
    poly (l ++ k) t = poly l t + wave t l.length * poly k t := by
  induction l with
  | nil => simp [poly,ceval]
  | cons x l ih =>
    rw [List.cons_append,poly_cons,poly_cons,ih,List.length_cons,Nat.cast_succ,wave_add]
    ring

theorem poly_reverse :
    poly (0::l.reverse) t = wave t l.length * conj (poly l t) := by
  induction l with
  | nil => simp [poly,ceval]
  | cons x l ih =>
    have hh : wave t 1 * conj (wave t 1) = 1 := by
      rw [wave_conj,wave_flip,← wave_add,add_neg_cancel,wave_zero]
    rw [List.reverse_cons,← List.cons_append,poly_concat,ih,List.length_cons,List.length_reverse,List.length_cons,
      Nat.cast_succ,wave_add,poly_cons,poly_cons,map_add,map_mul,map_intCast,
      show poly [] t = 0 from rfl]
    linear_combination -(wave t l.length * conj (poly l t)) * hh

theorem wave_gap (i : ℕ) :
    (wave t i * conj (wave t m)).re = cos (gap i m * t) := by
  rw [wave_conj,wave_flip,← wave_add,wave_cos,← sub_eq_add_neg]
  rcases le_total m i with h|h
  · rw [gap,Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h]
  · rw [gap,Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,← neg_sub (m:ℝ),
      neg_mul,cos_neg]

theorem cosine_value :
    cosine l m t = (total l - (poly l t * conj (wave t m)).re)/(2*sin (t/2)) := by
  unfold cosine loss
  simp only [← wave_gap m t,div_eq_mul_inv]
  rw [dot_mul,dot_sub,dot_const,mul_one,dot_real]

theorem cosine_integral :
    IntegrableOn (cosine l m) (Ioc 0 π) ∧ (∫ t in Ioc 0 π, cosine l m t) = debit l m := by
  obtain ⟨hi,he⟩ := dot_integral l (u := fun i ↦ loss (gap i m))
    (fun i ↦ (loss_integral _).1)
  simp only [(loss_integral _).2] at he
  exact ⟨hi,he⟩

end Histogram

end MathPapers.OneSidedSmoothing
