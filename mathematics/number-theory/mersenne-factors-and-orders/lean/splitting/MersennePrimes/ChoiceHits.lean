module

public import MersennePrimes.KummerInputs
import Mathlib.Tactic

/-! Independent choices of residue classes in one full squarefree period. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

@[expose] def choiceHits (R : ℕ → Finset ℕ) (D : Finset ℕ) (N : ℕ) :=
  (range N).filter (fun n ↦ ∀ p ∈ D, n%p ∈ R p)

theorem choiceHits_zero (R : ℕ → Finset ℕ) (D : Finset ℕ) :
    choiceHits R D 0 = ∅ := by simp [choiceHits]

theorem choiceHits_modEq {R : ℕ → Finset ℕ} {D : Finset ℕ} {a b : ℕ}
    (h : a ≡ b [MOD ∏ p ∈ D, p]) :
    (∀ p ∈ D, a%p ∈ R p) ↔ ∀ p ∈ D, b%p ∈ R p := by
  have he (p : ℕ) (hp : p ∈ D) : a%p = b%p := h.of_dvd (dvd_prod_of_mem id hp)
  exact ⟨fun ha p hp ↦ (he p hp) ▸ ha p hp,fun hb p hp ↦ (he p hp).symm ▸ hb p hp⟩

theorem choiceHits_step {R : ℕ → Finset ℕ} {D : Finset ℕ} {p : ℕ} (hp : 0 < p)
    (hd : 0 < ∏ l ∈ D, l) (hc : p.Coprime (∏ l ∈ D, l)) (hr : ∀ a ∈ R p, a < p) :
    (choiceHits R (insert p D) (p*∏ l ∈ D, l)).card =
      (R p).card * (choiceHits R D (∏ l ∈ D, l)).card := by
  let d := ∏ l ∈ D, l
  rw [← card_product]
  apply card_bij (fun n _ ↦ (n%p,n%d))
  · intro n hn
    obtain ⟨_,hh⟩ := mem_filter.mp hn
    rw [forall_mem_insert] at hh
    exact mem_product.mpr ⟨hh.1,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hd),
      (choiceHits_modEq (Nat.mod_modEq n d)).mpr hh.2⟩⟩
  · intro a ha b hb he
    have hu := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp (Prod.mk.inj he)
    exact hu.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hb,hb'⟩ := mem_filter.mp hb
    let n := Nat.chineseRemainder hc a b
    have hn : n.val%p = a := Eq.trans n.prop.1 (Nat.mod_eq_of_lt (hr a ha))
    have hm : n.val%d = b := Eq.trans n.prop.2 (Nat.mod_eq_of_lt (mem_range.mp hb))
    refine ⟨n.val,mem_filter.mpr ⟨mem_range.mpr
      (Nat.chineseRemainder_lt_mul hc _ _ hp.ne' hd.ne'),?_⟩,Prod.ext hn hm⟩
    rw [forall_mem_insert]
    exact ⟨hn.symm ▸ ha,(choiceHits_modEq n.prop.2).mpr hb'⟩

theorem choiceHits_period {R : ℕ → Finset ℕ} {D : Finset ℕ}
    (hp : ∀ p ∈ D, p.Prime) (hr : ∀ p ∈ D, ∀ a ∈ R p, a < p) :
    (choiceHits R D (∏ l ∈ D, l)).card = ∏ p ∈ D, (R p).card := by
  induction D using Finset.induction_on with
  | empty => simp [choiceHits]
  | @insert p D hpD ih =>
    rw [forall_mem_insert] at hp hr
    have hc : p.Coprime (∏ l ∈ D, l) := Nat.coprime_prod_right_iff.mpr fun l hl ↦
      (Nat.coprime_primes hp.1 (hp.2 l hl)).mpr (by rintro rfl; exact hpD hl)
    rw [prod_insert hpD,prod_insert hpD,
      choiceHits_step hp.1.pos (prod_pos fun l hl ↦ (hp.2 l hl).pos) hc hr.1,ih hp.2 hr.2]

end MersennePrimes
