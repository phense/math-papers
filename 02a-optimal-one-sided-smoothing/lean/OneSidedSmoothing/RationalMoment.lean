module

public import OneSidedSmoothing.Binomial

/-!
# Exact rational moments of powers of the squared modulus deficit
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


open Trial

def mulVec (l k : Vec) : Vec := multiply (2*(size l*size k)+1) l k

def spike (n : ℕ) (u : ℤ) := List.replicate n (0:ℤ) ++ [u]

def kernelVec (l : Vec) : Vec :=
  plus (spike l.length (total l ^ 2))
    (times (-1) (correlate (2*(size l*size l)+1) l))

def kernelPower (l : Vec) : ℕ → Vec
  | 0 => [1]
  | n+1 => mulVec (kernelPower l n) (kernelVec l)

def ratOdd : ℕ → ℚ
  | 0 => 0
  | n+1 => ratOdd n + 2/(2*(n:ℚ)+1)

def ratDot : Vec → (ℕ → ℚ) → ℚ
  | [],_ => 0
  | x::l,f => x*f 0 + ratDot l (fun i ↦ f (i+1))

def ratDebit (l : Vec) (m : ℕ) : ℚ := ratDot l (fun i ↦ ratOdd (gap i m))

def rawMoment (l : Vec) (n : ℕ) : ℚ :=
  -ratDebit (kernelPower l (n+1)) (n.succ * l.length) / ((total l:ℚ)^2)^(n+1)

variable (l k : Vec) (n : ℕ) (t : ℝ)

theorem ratOdd_cast : (ratOdd n:ℝ) = oddSum n := by
  induction n with
  | zero => simp [ratOdd,oddSum]
  | succ n ih =>
    rw [ratOdd,oddSum]
    push_cast
    rw [ih]

theorem ratDot_cast (f : ℕ → ℚ) :
    (ratDot l f:ℝ) = dot l (fun i ↦ (f i:ℝ)) := by
  induction l generalizing f with
  | nil => simp [ratDot,dot]
  | cons x l ih =>
    rw [ratDot,dot,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast,ih]

theorem ratDebit_cast : (ratDebit l n:ℝ) = debit l n := by
  simp only [ratDebit,ratDot_cast,ratOdd_cast,debit]

theorem poly_plus : poly (plus l k) t = poly l t + poly k t := by
  induction l generalizing k with
  | nil => simp [plus,poly,ceval]
  | cons x l ih =>
    cases k with
    | nil => simp [plus,poly,ceval]
    | cons y k =>
      rw [plus,poly_cons,poly_cons,poly_cons,ih]
      push_cast
      ring

theorem poly_times (x : ℤ) : poly (times x l) t = x * poly l t := by
  induction l with
  | nil => simp [times,poly,ceval]
  | cons y l ih =>
    change poly (x*y::times x l) t = _
    rw [poly_cons,poly_cons,ih]
    push_cast
    ring

theorem poly_spike (x : ℤ) : poly (spike n x) t = x * wave t n := by
  induction n with
  | zero => simp [poly,ceval,spike]
  | succ n ih =>
    rw [spike,List.replicate_succ,List.cons_append,poly_cons,← spike,ih,
      Nat.cast_succ,wave_add,Int.cast_zero]
    ring

theorem poly_kernelVec :
    poly (kernelVec l) t =
      (((total l:ℝ)^2-‖poly l t‖^2:ℝ):ℂ)*wave t l.length := by
  rw [kernelVec,poly_plus,poly_spike,poly_times,correlation (by omega)]
  push_cast
  ring

theorem poly_power :
    poly (kernelPower l n) t =
      ((((total l:ℝ)^2-‖poly l t‖^2)^n:ℝ):ℂ)*wave t (n*l.length:ℕ) := by
  induction n with
  | zero => simp [kernelPower,poly,ceval]
  | succ n ih =>
    rw [kernelPower,mulVec,poly_mul _ _ _ (by omega),ih,poly_kernelVec,
      pow_succ _ n,Nat.succ_mul,Nat.cast_add,wave_add,Complex.ofReal_mul]
    ring

theorem power_mass : total (kernelPower l (n+1)) = 0 := by
  have hh := poly_power l (n+1) 0
  rw [poly_zero,poly_zero,← Complex.ofReal_intCast (total l),Complex.norm_real,Real.norm_eq_abs,
    sq_abs,sub_self,zero_pow (by omega),Complex.ofReal_zero,zero_mul] at hh
  exact_mod_cast hh

theorem cosine_power :
    cosine (kernelPower l (n+1)) ((n+1)*l.length) t =
      -((total l:ℝ)^2 - ‖poly l t‖^2)^(n+1)/(2*sin (t/2)) := by
  rw [cosine_value,power_mass,Int.cast_zero,poly_power,mul_assoc,Complex.mul_conj,
    Complex.normSq_eq_norm_sq,wave_norm,one_pow,Complex.ofReal_one,mul_one,
    Complex.ofReal_re,zero_sub]

def ratio (l : Vec) (t : ℝ) : ℝ := ‖poly l t‖ / total l

def momentKernel (l : Vec) (n : ℕ) (t : ℝ) : ℝ :=
  (1-ratio l t ^ 2)^(n+1)/(2*sin (t/2))

theorem moment_integral (hp : 0 < (total l:ℝ)) :
    IntegrableOn (momentKernel l n) (Ioc 0 π) ∧
    (∫ t in Ioc 0 π, momentKernel l n t) = (rawMoment l n:ℝ) := by
  obtain ⟨hi,he⟩ := cosine_integral (kernelPower l (n+1)) ((n+1)*l.length)
  have hg : momentKernel l n = fun t ↦
      -cosine (kernelPower l (n+1)) ((n+1)*l.length) t / ((total l:ℝ)^2)^(n+1) := by
    funext y
    rw [momentKernel,ratio,cosine_power,div_pow,show (1:ℝ)-‖poly l y‖^2/(total l:ℝ)^2 =
      ((total l:ℝ)^2-‖poly l y‖^2)/(total l:ℝ)^2 by field_simp,div_pow]
    ring
  rw [hg]
  refine ⟨hi.neg.div_const _,?_⟩
  rw [integral_div,integral_neg,he,rawMoment]
  push_cast
  rw [ratDebit_cast]

end Histogram

end MathPapers.OneSidedSmoothing
