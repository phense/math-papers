module

public import OneSidedSmoothing.DualWitness

/-!
# Integer enclosures of the odd harmonic kernel and all its translates
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


open Trial

def next (R a : ℤ) (i : ℕ) := a + 2*R/(2*i+1)

def approx (R : ℤ) (j : ℕ) := (List.range j).foldl (next R) 0

def accumulate (R : ℤ) : ℤ → List ℕ → Vec
  | a,[] => [a]
  | a,i::j => a :: accumulate R (next R a i) j

theorem accumulate_eq (R a : ℤ) (l : List ℕ) : accumulate R a l = l.scanl (next R) a := by
  induction l generalizing a with
  | nil => simp [accumulate]
  | cons i l ih => simp [accumulate,ih]

def row (R : ℤ) (n : ℕ) : Vec := accumulate R 0 (List.range n)

def table (R : ℤ) (n : ℕ) : Vec := (row R n).reverse ++ (row R n).drop 1

def entry (l : Vec) (i : ℕ) := l[i]?.getD 0

theorem approx_succ (R : ℤ) (j : ℕ) :
    approx R (j+1) = approx R j + 2*R/(2*j+1) := by
  simp [approx,List.range_succ,next]

theorem approx_error (R : ℤ) (j : ℕ) :
    |oddSum j * R - (approx R j:ℝ)| ≤ j := by
  induction j with
  | zero => simp [oddSum,approx]
  | succ j ih =>
    let k : ℤ := 2*j+1
    have hk : 0 < k := by unfold k; positivity
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    have hl := Int.ediv_mul_le (2*R) hk.ne'
    have hu := Int.lt_ediv_add_one_mul_self (2*R) hk
    have hl' : (↑(2*R/k):ℝ)*k ≤ 2*R := by exact_mod_cast hl
    have hu' : 2*(R:ℝ) < ((↑(2*R/k):ℝ)+1)*k := by exact_mod_cast hu
    have ht : |2*(R:ℝ)/k - ↑(2*R/k)| ≤ 1 := by
      have hh := (le_div_iff₀ hk').mpr hl'
      have hi := (div_lt_iff₀ hk').mpr hu'
      rw [abs_of_nonneg (sub_nonneg.mpr hh)]
      linarith
    rw [oddSum,approx_succ,Int.cast_add,Nat.cast_succ,add_mul,div_mul_eq_mul_div,
      add_sub_add_comm]
    apply (abs_add_le _ _).trans (add_le_add ih ?_)
    simpa only [k,Int.cast_add,Int.cast_ofNat,Int.cast_mul,Int.cast_natCast,Int.cast_one] using ht

theorem row_get (R : ℤ) {n i : ℕ} (h : i ≤ n) : (row R n)[i]? = some (approx R i) := by
  simp only [row,accumulate_eq,List.getElem?_scanl,List.length_range,ite_eq_left h,
    List.take_range,min_eq_left h,approx]

theorem table_entry (R : ℤ) {n i : ℕ} (h : i ≤ 2*n) :
    entry (table R n) i = approx R (gap i n) := by
  have he : (row R n).length = n+1 := by simp [row,accumulate_eq]
  rw [entry,table,List.getElem?_append,List.length_reverse,he]
  split
  next hh =>
    rw [List.getElem?_reverse (by omega),he,row_get _ (by omega)]
    simp [gap,show i-n = 0 by omega]
  next hh =>
    rw [List.getElem?_drop,row_get _ (by omega)]
    change approx R _ = _
    congr 1
    unfold gap
    omega

theorem dot_entry (l : Vec) (i : ℕ) :
    dot l (fun j ↦ if j = i then 1 else 0) = (entry l i:ℝ) := by
  induction l generalizing i with
  | nil => simp [dot,entry]
  | cons x l ih =>
    cases i with
    | zero =>
      simp only [dot,ite_true,mul_one,Nat.succ_ne_zero,ite_false,dot_const,mul_zero,add_zero]
      simp [entry]
    | succ i =>
      simp only [dot,Nat.succ_inj,Nat.zero_ne_add_one,ite_false,mul_zero,zero_add,ih]
      simp [entry]

theorem approx_convolution {b R : ℤ} {l : Vec} {n m : ℕ}
    (h : 2*(size l * size (table R n)) < b) (hi : m ≤ n) (hl : l.length ≤ n+m+1) :
    (entry (multiply b l (table R n)) (n+m):ℝ) =
      dot l (fun i ↦ (approx R (gap i m):ℝ)) := by
  rw [← dot_entry,dot_multiply _ _ _ h]
  apply dot_congr
  intro i hlt
  have he : (fun j : ℕ ↦ if i+j = n+m then (1:ℝ) else 0) =
      (fun j ↦ if j = n+m-i then 1 else 0) := by
    funext j
    split <;> split <;> first | rfl | omega
  rw [he,dot_entry,table_entry R (by omega),show gap (n+m-i) n = gap i m by unfold gap; omega]

theorem debit_round {b R : ℤ} {l : Vec} {n m : ℕ}
    (h : 2*(size l * size (table R n)) < b) (hi : m ≤ n) (hl : l.length ≤ n+m+1) :
    |debit l m * R - (entry (multiply b l (table R n)) (n+m):ℝ)| ≤ size l * (n:ℝ) := by
  rw [approx_convolution h hi hl,debit,← dot_mul,← dot_sub]
  refine dot_bound _ _ ?_
  intro i hlt
  exact (approx_error _ _).trans (by exact_mod_cast (show gap i m ≤ n by unfold gap; omega))

end Histogram

end MathPapers.OneSidedSmoothing
