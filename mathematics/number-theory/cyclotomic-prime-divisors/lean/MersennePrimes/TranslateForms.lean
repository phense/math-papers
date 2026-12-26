module

public import PaperLib.NumberTheory.Sieve.LinearFormSieve
import Mathlib.Tactic

/-! Translation preserves all local solution counts and the Selberg denominator. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

@[expose] def translatedForms {g : ℕ} (a b : Fin g → ℤ) (A : ℤ) (i : Fin g) :=
  a i*A+b i

theorem translatedForms_solutions {g : ℕ} (a b : Fin g → ℤ) (A : ℤ) (m : ℕ) :
    Int.linearFormSolutionCount g a (translatedForms a b A) m =
      Int.linearFormSolutionCount g a b m := by
  by_cases hm : m = 0
  · simp [hm]
  let : NeZero m := ⟨hm⟩
  rw [Int.linearFormSolutionCount_eq_card_zmod,Int.linearFormSolutionCount_eq_card_zmod]
  have he (x : ZMod m) :
      ∏ i, ((a i:ZMod m)*x+(translatedForms a b A i:ZMod m)) =
        ∏ i, ((a i:ZMod m)*(x+A)+(b i:ZMod m)) := by
    refine prod_congr rfl fun i _ ↦ ?_
    unfold translatedForms
    push_cast
    ring
  refine card_bij (fun x _ ↦ x+A) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ add_right_cancel h)
    (fun y hy ↦ ⟨y-A,?_,sub_add_cancel _ _⟩)
  · simpa only [mem_filter,mem_univ,he] using hx
  · simpa only [mem_filter,mem_univ,he,sub_add_cancel] using hy

theorem translatedForms_nu {g : ℕ} (a b : Fin g → ℤ) (A : ℤ) :
    Int.linearFormNu g a (translatedForms a b A) = Int.linearFormNu g a b := by
  ext d
  simp only [Int.linearFormNu_apply,translatedForms_solutions]

theorem same_selbergSum {s t : BoundingSieve} (hp : s.prodPrimes = t.prodPrimes)
    (hn : s.nu = t.nu) (z : ℕ) : s.selbergSum z = t.selbergSum z := by
  simp only [BoundingSieve.selbergSum_def,BoundingSieve.selbergTerms_apply,hp,hn]

end MersennePrimes
