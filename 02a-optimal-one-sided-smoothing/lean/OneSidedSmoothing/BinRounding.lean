module

public import OneSidedSmoothing.RationalGain

/-!
# Rounding a length law while keeping the bin mass fixed
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


open Trial Finset

def counts (l : Vec) (j : ℕ) : ℝ := entry (0::l) j

def record (n : ℕ) (u : ℕ → ℤ) := (List.range n).map fun i ↦ u (i+1)

theorem record_counts (n : ℕ) (u : ℕ → ℤ) (h : u 0 = 0) {j : ℕ} (hj : j ≤ n) :
    counts (record n u) j = u j := by
  cases j with
  | zero => simp [counts,entry,h]
  | succ j => simp [counts,entry,record,List.getElem?_range (by omega : j < n)]

theorem counts_mean (l : Vec) : mean l.length (counts l) = total (tails l) := by
  have hh := dot_sum (0::l) (fun j ↦ (j:ℝ))
  simp only [dot,Int.cast_zero,zero_mul,zero_add,Nat.cast_succ,dot_length,List.length_cons] at hh
  exact hh.symm

theorem total_nn {l : Vec} (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ total l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [total]
    exact add_nonneg (h _ (by simp)) (ih (fun y hy ↦ h y (by simp [hy])))

theorem total_le_tails {l : Vec} (h : ∀ x ∈ l, 0 ≤ x) : total l ≤ total (tails l) := by
  induction l with
  | nil => exact le_rfl
  | cons x l ih =>
    have hn : ∀ y ∈ l, 0 ≤ y := fun y hy ↦ h y (by simp [hy])
    rw [tails,total]
    exact le_add_of_nonneg_right ((total_nn hn).trans (ih hn))

theorem total_pos {l : Vec} (h : ∀ x ∈ l, 0 ≤ x) (hp : 0 < total (tails l)) : 0 < total l := by
  induction l with
  | nil => simp [tails,total] at hp
  | cons x l ih =>
    have hn : ∀ y ∈ l, 0 ≤ y := fun y hy ↦ h y (by simp [hy])
    rw [tails,total] at hp
    by_cases ht : 0 < total (tails l)
    · exact add_pos_of_nonneg_of_pos (h x (by simp)) (ih hn ht)
    · linarith

theorem le_total {l : Vec} (h : ∀ x ∈ l, 0 ≤ x) : ∀ x ∈ l, x ≤ total l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hn : ∀ y ∈ l, 0 ≤ y := fun y hy ↦ h y (by simp [hy])
    rw [total]
    rintro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact le_add_of_nonneg_right (total_nn hn)
    · exact (ih hn y hy).trans (le_add_of_nonneg_left (h _ (by simp)))

def quantized (n : ℕ) (K : ℕ) (u : ℕ → ℝ) (j : ℕ) : ℤ :=
  if j = 0 then 0 else ⌊u j⌋ +
    if j = 1 then (K:ℤ) - ∑ i ∈ range (n+1), ⌊u i⌋ * i else 0

variable {u : ℕ → ℝ} {n K : ℕ}

theorem floor_sum_le (hm : mean n u = (K:ℝ)) :
    ∑ i ∈ range (n+1), ⌊u i⌋ * (i:ℤ) ≤ K := by
  have hh : ∑ i ∈ range (n+1), (⌊u i⌋:ℝ) * i ≤ K := by
    rw [← hm]
    exact sum_le_sum (fun i _ ↦ mul_le_mul_of_nonneg_right (Int.floor_le _) (by positivity))
  exact_mod_cast hh

theorem quantized_sum (hn : 0 < n) (u : ℕ → ℝ) (K : ℕ) :
    ∑ i ∈ range (n+1), quantized n K u i * (i:ℤ) = K := by
  let d : ℤ := K - ∑ i ∈ range (n+1), ⌊u i⌋ * i
  have he (i : ℕ) : quantized n K u i * (i:ℤ) = ⌊u i⌋ * i + if i=1 then d else 0 := by
    by_cases hi : i = 0
    · simp [hi,quantized]
    by_cases hj : i = 1
    · simp [hj,quantized,d]
    simp [quantized,hi,hj]
  simp only [he,sum_add_distrib,sum_ite_eq',Finset.mem_range,ite_eq_left (by omega : 1 < n+1)]
  unfold d
  ring

theorem allocate (hn : 0 < n) (hu : ∀ j, 0 ≤ u j) (hm : mean n u = (K:ℝ)) :
    ∃ l : Vec, l.length = n ∧ (∀ x ∈ l, 0 ≤ x) ∧ total (tails l) = (K:ℤ) ∧
      ∀ j ≤ n, 2 ≤ j → 0 ≤ u j - counts l j ∧ u j - counts l j ≤ 1 := by
  let q := quantized n K u
  let l := record n q
  have he : l.length = n := by simp [l,record]
  have hq : q 0 = 0 := by simp [q,quantized]
  refine ⟨l,he,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    have := floor_sum_le hm
    simp only [q,quantized,Nat.succ_ne_zero,ite_false]
    exact add_nonneg (Int.floor_nonneg.mpr (hu _)) (by split <;> omega)
  · have hh : mean n (counts l) = (K:ℝ) := by
      have hh := quantized_sum hn u K
      rw [mean]
      have hg : (∑ j ∈ range (n+1), counts l j * j) =
          ∑ j ∈ range (n+1), (q j:ℝ)*j :=
        sum_congr rfl fun j hj ↦ by rw [show counts l j = q j from record_counts _ _ hq
          (by have := Finset.mem_range.mp hj; omega)]
      rw [hg]
      exact_mod_cast hh
    rw [← he,counts_mean] at hh
    exact_mod_cast hh
  · intro j hj hj'
    rw [show counts l j = q j from record_counts _ _ hq hj]
    simp only [q,quantized,ite_eq_right (by omega : j ≠ 0),ite_eq_right (by omega : j ≠ 1),
      add_zero]
    exact ⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one (u j)]⟩

end Histogram

end MathPapers.OneSidedSmoothing
