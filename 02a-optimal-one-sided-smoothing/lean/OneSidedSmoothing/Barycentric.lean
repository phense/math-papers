module

public import OneSidedSmoothing.Aliases

/-!
# Linear rounding preserves mass and mean with a bounded second moment error
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


open Finset

theorem support_tent {x : ℝ} {a j : ℤ} (ha : (a:ℝ) ≤ x) (hb : x < a+1)
    (hj : j ∉ ({a,a+1} : Finset ℤ)) : tent (x-j) = 0 := by
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
  apply tent_zero
  have he : j+1 ≤ a ∨ a+2 ≤ j := by omega
  rcases he with h|h
  · have hh : (j:ℝ)+1 ≤ a := by exact_mod_cast h
    linarith [le_abs_self (x-j)]
  · have hh : (a:ℝ)+2 ≤ j := by exact_mod_cast h
    linarith [neg_le_abs (x-j)]

theorem pair_sum {E : Type*} [AddCommMonoid E] {N k : ℕ} (hk : k < N)
    (f : ℕ → E) (hf : ∀ j ∉ ({k,k+1}:Finset ℕ), f j = 0) :
    (∑ j ∈ range (N+1), f j) = f k + f (k+1) := by
  have hs : ({k,k+1} : Finset ℕ) ⊆ range (N+1) := by
    intro j hj
    simp at hj ⊢
    omega
  rw [← sum_subset hs (fun j _ hj ↦ hf j hj),sum_pair (by omega : k ≠ k+1)]

variable {N : ℕ} {x : ℝ}

theorem finite_interpolation (hx : x ∈ Ico (0:ℝ) N) (f : ℕ → ℝ) :
    let k := ⌊x⌋₊
    (∑ j ∈ range (N+1), tent (x-j) * f j) =
      (1-(x-k)) * f k + (x-k) * f (k+1) := by
  let k := ⌊x⌋₊
  have ha : (k:ℝ) ≤ x := Nat.floor_le hx.1
  have hb : x < k+1 := Nat.lt_floor_add_one _
  have hk : k < N := by exact_mod_cast ha.trans_lt hx.2
  rw [pair_sum hk]
  · have h₀ : tent (x-k) = 1-(x-k) := by
      rw [tent,abs_of_nonneg (by linarith),max_eq_left (by linarith)]
    have h₁ : tent (x-((k+1:ℕ):ℝ)) = x-k := by
      push_cast
      rw [tent,abs_of_nonpos (by linarith),max_eq_left (by linarith)]
      ring
    rw [h₀,h₁]
  · intro j hj
    have hh : (j:ℤ) ∉ ({(k:ℤ),(k:ℤ)+1}:Finset ℤ) := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj ⊢
      omega
    have he := support_tent (x := x) (by exact_mod_cast ha) (by exact_mod_cast hb) hh
    push_cast at he
    rw [he,zero_mul]

theorem finite_tents (hx : x ∈ Ico (0:ℝ) N) :
    (∑ j ∈ range (N+1), tent (x-j)) = 1 := by
  simpa using finite_interpolation hx (fun _ ↦ 1)

theorem finite_mean (hx : x ∈ Ico (0:ℝ) N) :
    (∑ j ∈ range (N+1), tent (x-j) * j) = x := by
  rw [finite_interpolation hx (fun j ↦ j)]
  push_cast
  ring

theorem finite_second (hx : x ∈ Ico (0:ℝ) N) :
    (∑ j ∈ range (N+1), tent (x-j) * j^2) ≤ x^2+1/4 := by
  rw [finite_interpolation hx (fun j ↦ j^2)]
  push_cast
  nlinarith [sq_nonneg (x-⌊x⌋₊-1/2)]

theorem finite_alias (hx : x ∈ Ico (0:ℝ) N) (t : ℝ) :
    (∑ j ∈ range (N+1), wave t j * (tent (x-j):ℂ)) =
      ∑' k : ℤ, (factor (freq t k):ℂ) * wave (freq t k) x := by
  rw [← cardinal_sum]
  let k := ⌊x⌋₊
  have ha : ((k:ℤ):ℝ) ≤ x := by simpa [k] using Nat.floor_le hx.1
  have hb : x < ((k:ℤ):ℝ)+1 := by simpa [k] using Nat.lt_floor_add_one x
  have hk : k < N := by exact_mod_cast ha.trans_lt hx.2
  rw [tsum_eq_sum (s := ({(k:ℤ),(k:ℤ)+1}:Finset ℤ))
    (fun j hj ↦ by rw [support_tent ha hb hj,Complex.ofReal_zero,mul_zero]),
    sum_pair (by omega : (k:ℤ) ≠ (k:ℤ)+1),pair_sum hk]
  · push_cast
    rfl
  · intro j hj
    have hh : (j:ℤ) ∉ ({(k:ℤ),(k:ℤ)+1}:Finset ℤ) := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj ⊢
      omega
    have he := support_tent ha hb hh
    push_cast at he
    rw [he,Complex.ofReal_zero,mul_zero]

end Histogram

end MathPapers.OneSidedSmoothing
