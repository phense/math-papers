module

public import OneSidedSmoothing.OddTable

/-!
# An integer certificate for the lower bound on the half-line
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


open Trial

def below : ℤ → ℤ → ℕ → Vec → Bool
  | _,_,0,_ => true
  | _,_,_+1,[] => false
  | A,B,j+1,x::l => decide (x ≤ A+B) && below (A+2*B) B j l

variable {b R A B : ℤ} {n N m k : ℕ} {l : Vec} {a : ℝ}

theorem below_entry (h : below A B N l = true) (i : ℕ) (hi : i < N) :
    entry l i ≤ A+B*(2*i+1) := by
  induction N generalizing l A i with
  | zero => omega
  | succ N ih =>
    cases l with
    | nil => simp [below] at h
    | cons x l =>
      simp only [below,Bool.and_eq_true,decide_eq_true_eq] at h
      cases i with
      | zero => simpa [entry] using h.1
      | succ i =>
        rw [entry,List.getElem?_cons_succ,← entry,Nat.cast_succ]
        linarith only [ih h.2 i (by omega)]

def test (b R A B : ℤ) (n m N : ℕ) (l : Vec) : Bool :=
  below A B N ((multiply b l (table R n)).drop (n+m))

theorem test_entry (h : test b R A B n m N l = true) (i : ℕ) (hi : i < N) :
    entry (multiply b l (table R n)) (n+(i+m)) ≤ A+B*(2*i+1) := by
  have hh := below_entry h i hi
  rwa [entry,List.getElem?_drop,show n+m+i=n+(i+m) by omega,← entry] at hh

theorem test_correct (hR : 0 < (R:ℝ)) (h : 2*(size l * size (table R n)) < b)
    (hi : N + m ≤ n) (hl : l.length ≤ n+m+1) (ht : test b R A B n m N l = true) :
    ∀ i < N, debit l (i+m) ≤ (A + (size l:ℝ)*n)/R + (2*B/(R:ℝ))*(i+1/2) := by
  intro i hlt
  have he : (entry (multiply b l (table R n)) (n+(i+m)):ℝ) ≤ A+B*(2*(i:ℝ)+1) := by
    exact_mod_cast test_entry ht i hlt
  have hh := (abs_le.mp (debit_round (m := i+m) h (by omega) (by omega))).2
  rw [div_mul_eq_mul_div,← add_div,le_div_iff₀ hR]
  linarith only [he,hh]

/-- The dual polynomial has coefficients l/total l and frequencies shifted
by -m. The integer comparison uses a line of slope 2B before rescaling. -/
theorem integer_dual {M s e : ℤ} (ha : 0 < a) (hN : 6*a ≤ N)
    (hM : 0 < (M:ℝ)) (hR : 0 < (R:ℝ)) (hB : 0 ≤ (B:ℝ))
    (hi : N + m ≤ n) (hl : l.length ≤ n+m+1) (hk : l.length ≤ 2^k)
    (htotal : total l = M) (hsize : size l ≤ s)
    (h : 2*(size l * size (table R n)) < b) (h' : 2*(size l * size l) < b)
    (ht : test b R A B n m N l = true) (hf : size (fee b l) ≤ e) :
    log 4 + log a -
      ((A + (s:ℝ)*n)/R + (2*B/(R:ℝ))*(a+1/(12*a)) + e * (2+(k:ℝ)) / (2*M)) / M ≤
        seriesValue := by
  have hh := dual_witness ha hN (htotal.symm ▸ hM : 0 < (total l:ℝ))
    h' (by positivity) (test_correct hR h hi hl ht)
  rw [htotal] at hh
  have hd := (fee_size l b hk).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hf : (size (fee b l):ℝ) ≤ e) (by positivity))
  refine le_trans (sub_le_sub_left (div_le_div_of_nonneg_right (add_le_add
    (add_le_add (div_le_div_of_nonneg_right (add_le_add le_rfl ?_) hR.le) le_rfl)
    (div_le_div_of_nonneg_right hd (by positivity))) hM.le) _) hh
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hsize) (by positivity)

end Histogram

end MathPapers.OneSidedSmoothing
