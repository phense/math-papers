module

public import OneSidedSmoothing.Functional

/-!
# Kernel reduction of signed convolution by Kronecker substitution
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


open Trial

def radix (b : ℤ) : Vec → ℤ
  | [] => 0
  | x :: l => x + b * radix b l

def digits (b : ℤ) : ℕ → ℤ → Vec
  | 0,_ => []
  | n+1,x =>
    let y := x + b/2
    (y%b - b/2) :: digits b n (y/b)

def decode (w : ℕ) : ℕ → ℕ → Vec
  | 0,_ => []
  | n+1,x => (((x % 2^w : ℕ):ℤ) - 2^(w-1)) :: decode w n (x / 2^w)

variable (l k : Vec) (b : ℤ)

theorem size_plus : size (plus l k) ≤ size l + size k := by
  induction l generalizing k with
  | nil => simp [plus,size]
  | cons x l ih =>
    cases k with
    | nil => simp [plus,size]
    | cons y k =>
      rw [plus,size,size,size]
      linarith [ih k,abs_add_le x y]

theorem size_times (x : ℤ) : size (times x l) = |x| * size l := by
  induction l with
  | nil => simp [times,size]
  | cons y l ih =>
    change size (x*y::times x l) = _
    rw [size,size,ih,abs_mul,mul_add]

theorem size_product : size (product l k) ≤ size l * size k := by
  induction l with
  | nil => simp [product,size]
  | cons x l ih =>
    rw [product,size,add_mul]
    refine (size_plus _ _).trans ?_
    rw [size_times,size,abs_zero,zero_add]
    exact add_le_add le_rfl ih

theorem radix_plus : radix b (plus l k) = radix b l + radix b k := by
  induction l generalizing k with
  | nil => simp [plus,radix]
  | cons x l ih =>
    cases k with
    | nil => simp [plus,radix]
    | cons y k =>
      rw [plus,radix,radix,radix,ih]
      ring

theorem radix_times (x : ℤ) : radix b (times x l) = x * radix b l := by
  induction l with
  | nil => simp [times,radix]
  | cons y l ih =>
    change radix b (x*y::times x l) = _
    rw [radix,radix,ih]
    ring

theorem radix_product : radix b (product l k) = radix b l * radix b k := by
  induction l with
  | nil => simp [product,radix]
  | cons x l ih =>
    rw [product,radix_plus,radix_times,radix,radix,ih]
    ring

theorem length_plus : (plus l k).length = max l.length k.length := by
  induction l generalizing k with
  | nil => simp [plus]
  | cons x l ih =>
    cases k with
    | nil => simp [plus]
    | cons y k => simp only [plus,List.length_cons,ih]; omega

theorem length_product : (product l k).length ≤ l.length + k.length := by
  induction l with
  | nil => simp [product]
  | cons x l ih =>
    simp only [product,length_plus,times,List.length_map,List.length_cons]
    omega

private theorem next_digit {x y : ℤ} {n : ℕ} (h : 2*|x| < b) :
    digits b (n+1) (x+b*y) = x :: digits b n y := by
  have ha := neg_le_abs x
  have hb := le_abs_self x
  have hn : 0 ≤ x+b/2 := by omega
  have hm : x+b/2 < b := by omega
  rw [digits]
  rw [add_right_comm,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hn hm,add_sub_cancel_right,
    Int.add_mul_ediv_left _ _ (by omega),Int.ediv_eq_zero_of_lt hn hm,zero_add]

theorem digits_correct {n : ℕ} (h : 2*size l < b) (hn : l.length ≤ n) (f : ℕ → ℝ) :
    dot (digits b n (radix b l)) f = dot l f := by
  induction n generalizing l f with
  | zero =>
    have : l = [] := by simpa using hn
    rw [this,digits]
  | succ n ih =>
    cases l with
    | nil =>
      have he : digits b (n+1) (radix b []) = 0 :: digits b n (radix b []) := by
        simpa [radix] using next_digit b (x := 0) (y := 0) (n := n) (by simpa [size] using h)
      rw [he]
      simp only [dot,ih [] h (by simp),Int.cast_zero,zero_mul,zero_add]
    | cons x l =>
      rw [size] at h
      rw [List.length_cons] at hn
      rw [radix,next_digit b (by linarith [size_nn l]),dot,dot,
        ih _ (by linarith [abs_nonneg x]) (by omega)]

theorem length_digits (b : ℤ) (n : ℕ) (v : ℤ) : (digits b n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => rw [digits,List.length_cons,ih]

end Histogram

end MathPapers.OneSidedSmoothing
