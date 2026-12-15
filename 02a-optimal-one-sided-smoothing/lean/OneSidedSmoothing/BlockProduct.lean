module

public import OneSidedSmoothing.Kronecker

/-!
# Balanced splitting for checking high-degree convolution products
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


open Trial

def encode (b : ℤ) : ℕ → Vec → ℤ
  | 0,l => radix b l
  | d+1,l =>
    let m := l.length/2
    encode b d (l.take m) + b^m * encode b d (l.drop m)

def unpack (b : ℤ) : ℕ → ℕ → ℤ → Vec
  | 0,n,x => digits b n x
  | d+1,n,x =>
    let m := n/2
    let B := b^m
    let y := x + B/2
    unpack b d m (y%B - B/2) ++ unpack b d (n-m) (y/B)

/-- The splitting depth only affects the cost of checking large numerals. -/
def multiply (b : ℤ) (l k : Vec) : Vec :=
  unpack b 7 (l.length+k.length) (encode b 7 l * encode b 7 k)

variable (l k : Vec) (b : ℤ)

theorem radix_split (n : ℕ) :
    radix b l = radix b (l.take n) + b^n * radix b (l.drop n) := by
  induction n generalizing l with
  | zero => simp [radix]
  | succ n ih =>
    cases l with
    | nil => simp [radix]
    | cons x l =>
      simp only [List.take_succ_cons,List.drop_succ_cons,radix,pow_succ]
      rw [ih l]
      ring

theorem size_split (n : ℕ) :
    size l = size (l.take n) + size (l.drop n) := by
  induction n generalizing l with
  | zero => simp [size]
  | succ n ih =>
    cases l with
    | nil => simp [size]
    | cons x l =>
      simp only [List.take_succ_cons,List.drop_succ_cons,size]
      rw [ih l,add_assoc]

theorem dot_split (n : ℕ) (f : ℕ → ℝ) :
    dot l f = dot (l.take n) f + dot (l.drop n) (fun i ↦ f (i+n)) := by
  induction n generalizing l f with
  | zero => simp [dot]
  | succ n ih =>
    cases l with
    | nil => simp [dot]
    | cons x l =>
      simp only [List.take_succ_cons,List.drop_succ_cons,dot]
      rw [ih l,add_assoc]
      simp only [add_assoc]

theorem dot_concat (f : ℕ → ℝ) :
    dot (l++k) f = dot l f + dot k (fun i ↦ f (i+l.length)) := by
  rw [dot_split _ l.length,List.take_left,List.drop_left]

theorem encode_eq (d : ℕ) : encode b d l = radix b l := by
  induction d generalizing l with
  | zero => rfl
  | succ d ih =>
    rw [encode,ih,ih]
    exact (radix_split _ _ _).symm

theorem length_unpack (d n : ℕ) (x : ℤ) : (unpack b d n x).length = n := by
  induction d generalizing n x with
  | zero => exact length_digits _ _ _
  | succ d ih =>
    rw [unpack,List.length_append,ih,ih]
    omega

private theorem abs_radix {n : ℕ} (hb : 1 ≤ b) (hn : l.length ≤ n+1) :
    |radix b l| ≤ size l * b^n := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil => simp [radix,size]
    | cons x l =>
      have : l = [] := by simpa using hn
      simp [this,radix,size]
  | succ n ih =>
    cases l with
    | nil => simp [radix,size]
    | cons x l =>
      rw [radix,size,add_mul]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hb)
      · rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ b),pow_succ,← mul_assoc,mul_comm _ b]
        exact mul_le_mul_of_nonneg_left (ih _ (by simpa using hn)) (by omega)

theorem block_bound {n : ℕ} (h : 2*size l < b) (hn : l.length ≤ n) :
    2*|radix b l| < b^n := by
  have hb : 1 ≤ b := by have := size_nn l; omega
  cases n with
  | zero =>
    have : l = [] := by simpa using hn
    simp [this,radix]
  | succ n =>
    calc
      _ ≤ 2*(size l*b^n) := by gcongr; exact abs_radix _ _ hb hn
      _ < b^(n+1) := by
        rw [← mul_assoc,pow_succ']
        exact mul_lt_mul_of_pos_right h (pow_pos (by omega : 0 < b) _)

private theorem unpack_step (d n : ℕ) {x y : ℤ} (h : 2*|x| < b^(n/2)) :
    unpack b (d+1) n (x+b^(n/2)*y) =
      unpack b d (n/2) x ++ unpack b d (n-n/2) y := by
  have ha := neg_le_abs x
  have hb := le_abs_self x
  have hn : 0 ≤ x+b^(n/2)/2 := by omega
  have hm : x+b^(n/2)/2 < b^(n/2) := by omega
  rw [unpack,add_right_comm,Int.add_mul_emod_self_left,Int.emod_eq_of_lt hn hm,
    add_sub_cancel_right,Int.add_mul_ediv_left _ _ (by omega),Int.ediv_eq_zero_of_lt hn hm,zero_add]

theorem unpack_correct (d : ℕ) {n : ℕ} (h : 2*size l < b) (hn : l.length ≤ n)
    (f : ℕ → ℝ) : dot (unpack b d n (radix b l)) f = dot l f := by
  induction d generalizing l n f with
  | zero => exact digits_correct _ _ h hn _
  | succ d ih =>
    have hs := size_split l (n/2)
    have h₁ : 2*size (l.take (n/2)) < b := by have := size_nn (l.drop (n/2)); omega
    have h₂ : 2*size (l.drop (n/2)) < b := by have := size_nn (l.take (n/2)); omega
    have ht : (l.take (n/2)).length ≤ n/2 := by simp
    rw [radix_split l b (n/2),unpack_step _ _ _ (block_bound _ _ h₁ ht),dot_concat,
      length_unpack,ih _ h₁ ht,ih _ h₂ (by rw [List.length_drop]; omega)]
    exact (dot_split l _ _).symm

/-- One integer multiplication computes the convolution. The sole bound on
the radix prevents carries, including for negative coefficients. -/
theorem dot_multiply (h : 2*(size l * size k) < b) (f : ℕ → ℝ) :
    dot (multiply b l k) f = dot l (fun i ↦ dot k (fun j ↦ f (i+j))) := by
  rw [multiply,encode_eq,encode_eq,← radix_product,unpack_correct _ _ _
    (by linarith [size_product l k]) (length_product l k),dot_product]

end Histogram

end MathPapers.OneSidedSmoothing
