module

public import MersennePrimes.RadicalAction
import Mathlib.Tactic

/-! The inertia group and the residue field at primes passing the joint test. -/

public section
noncomputable section
namespace MersennePrimes
open NumberField IsDedekindDomain Finset

theorem radicalPair_unramified {K : Type*} [Field K] [NumberField K] {n r q : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hd : r ∣ n) (hk : radicalPair n r K)
    (hq : q.Prime) (hq₂ : 2 < q) (hnq : n < q)
    (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (Ideal.span {(q:ℤ)})] :
    (Ideal.span {(q:ℤ)}).ramificationIdxIn (𝓞 K) = 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ := radicalPair_galois hn hr hd hk
  rw [← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(K/ℚ)) _ P]
  have hs (σ : P.inertia Gal(K/ℚ)) : (σ : Gal(K/ℚ)) = 1 := by
    refine radicalAction_one hn hr hd hk hq hq₂ hnq (P := P) Nat.one_pos ?_
      (by simp) (by simp)
    simpa only [pow_one] using (Ideal.mem_inertia.mp σ.property)
  let _ : Subsingleton (P.inertia Gal(K/ℚ)) :=
    ⟨fun σ τ ↦ Subtype.ext ((hs σ).trans (hs τ).symm)⟩
  exact Nat.card_of_subsingleton (1 : P.inertia Gal(K/ℚ))

theorem radicalFinite_card {F : Type*} [Field F] {q : ℕ} (hq : q.Prime)
    [CharP F q] (hf : ∀ a : F, a^q = a) : Nat.card F = q := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hs : Function.Surjective (Subtype.val : (⊥ : Subfield F) → F) :=
    fun x ↦ ⟨⟨x,(Subfield.mem_bot_iff_pow_eq_self F q).mpr (hf x)⟩,rfl⟩
  exact (Nat.card_eq_of_bijective _ ⟨Subtype.val_injective,hs⟩).symm.trans (Subfield.card_bot F q)

theorem radicalPair_norm {K : Type*} [Field K] [NumberField K] {n r q : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hd : r ∣ n) (hk : radicalPair n r K)
    (hq : q.Prime) (hq₂ : 2 < q) (hnq : n < q) (ht : jointTest n r q)
    (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (Ideal.span {(q:ℤ)})] :
    Ideal.absNorm P = q := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ := radicalPair_galois hn hr hd hk
  let σ := arithFrobAt ℤ Gal(K/ℚ) P
  have hc : Nat.card (ℤ ⧸ P.under ℤ) = q := by
    rw [← P.over_def (Ideal.span {(q:ℤ)})]
    exact (Nat.card_congr (Int.quotientSpanNatEquivZMod q).toEquiv).trans (Nat.card_zmod q)
  have he (x : 𝓞 K) : σ • x - x^q ∈ P := by
    have hg := IsArithFrobAt.arithFrobAt ℤ Gal(K/ℚ) P x
    rw [hc] at hg
    exact hg
  have hs := radicalAction_one hn hr hd hk hq hq₂ hnq hq.pos he ht.1 ht.2
  let _ : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  let _ := radicalChar hq P
  rw [Ideal.absNorm_apply,Submodule.cardQuot_apply]
  apply radicalFinite_card hq
  intro x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  have hy := he y
  rw [hs,one_smul] at hy
  rw [← map_pow]
  exact (Ideal.Quotient.eq.mpr hy).symm

end MersennePrimes
