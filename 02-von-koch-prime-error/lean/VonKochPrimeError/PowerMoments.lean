module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# An elementary bound for consecutive power sums

Subtract the next moment divided by one node. The resulting sum
has one fewer term. Iteration works for complex weights, repeated
nodes and every nonempty block of as many observations as nodes.
-/

@[expose] public section
open Finset
open scoped Classical

namespace MathPapers.VonKochPrimeError.Masks
noncomputable section

variable {ι : Type*}

def moment (S : Finset ι) (u w : ι → ℂ) (k : ℕ) : ℂ := ∑ i ∈ S, w i * u i^k

lemma eliminate {S : Finset ι} {u : ι → ℂ} {i : ι} (hi : i ∉ S) (hu : u i ≠ 0)
    (w : ι → ℂ) (k : ℕ) :
    moment S u (fun j => w j*(1-(u i)⁻¹*u j)) k =
      moment (insert i S) u w k - (u i)⁻¹ * moment (insert i S) u w (k+1) := by
  rw [moment,moment,moment,sum_insert hi,sum_insert hi,mul_add,pow_succ,
    show (u i)⁻¹ * (w i * (u i^k * u i)) = w i * u i^k by field_simp,
    add_sub_add_left_eq_sub,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_succ]
  ring

lemma moment_bound {u : ι → ℂ} (S : Finset ι) {A : ℝ} (ha : 0 ≤ A)
    (hu : ∀ i ∈ S, u i ≠ 0) (hn : ∀ i ∈ S, ‖(u i)⁻¹‖ ≤ A)
    (w : ι → ℂ) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ S.card → ‖moment S u w k‖ ≤ ε) :
    ‖moment S u w 0‖ ≤ ((1+A)^S.card-1)*ε := by
  induction S using Finset.induction_on generalizing w ε with
  | empty => simp [moment]
  | @insert i S hi ih =>
    let w' := fun j => w j*(1-(u i)⁻¹*u j)
    have hh := eliminate hi (hu i (mem_insert_self ..)) w
    have hc := hn i (mem_insert_self ..)
    rw [card_insert_of_notMem hi] at h ⊢
    have h₁ (k : ℕ) (hk : k ≤ S.card) :
        ‖(u i)⁻¹ * moment (insert i S) u w (k+1)‖ ≤ A*ε := by
      rw [norm_mul]
      exact mul_le_mul hc (h _ (by omega) (by omega)) (norm_nonneg _) ha
    have h₂ : ‖moment S u w' 0‖ ≤ ((1+A)^S.card-1)*((1+A)*ε) := by
      refine ih (fun j hj => hu j (mem_insert_of_mem hj)) (fun j hj =>
        hn j (mem_insert_of_mem hj)) w' (by positivity) ?_
      intro k hk hk'
      rw [show moment S u w' k = _ from hh k]
      exact (norm_sub_le ..).trans ((add_le_add (h k hk (by omega)) (h₁ k hk')).trans_eq (by ring))
    have ht : moment (insert i S) u w 0 =
        moment S u w' 0 + (u i)⁻¹ * moment (insert i S) u w (0+1) := by
      rw [show moment S u w' 0 = _ from hh 0,sub_add_cancel]
    rw [ht]
    refine (norm_add_le ..).trans ((add_le_add h₂ (h₁ 0 (Nat.zero_le _))).trans_eq ?_)
    rw [pow_succ]
    ring

theorem some_moment {u : ι → ℂ} {S : Finset ι} (hs : S.Nonempty) {A : ℝ} (ha : 0 ≤ A)
    (hu : ∀ i ∈ S, u i ≠ 0) (hn : ∀ i ∈ S, ‖(u i)⁻¹‖ ≤ A)
    (w : ι → ℂ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ S.card ∧
      ‖moment S u w 0‖ ≤ ((1+A)^S.card-1)*‖moment S u w k‖ := by
  obtain ⟨k,hk,h⟩ := Finset.exists_max_image (Finset.Icc 1 S.card)
    (fun k => ‖moment S u w k‖) (nonempty_Icc.mpr (card_pos.mpr hs))
  exact ⟨k,(mem_Icc.mp hk).1,(mem_Icc.mp hk).2,
    moment_bound S ha hu hn w (norm_nonneg _) (fun j h₁ h₂ => h _ (mem_Icc.mpr ⟨h₁,h₂⟩))⟩

end
end MathPapers.VonKochPrimeError.Masks
