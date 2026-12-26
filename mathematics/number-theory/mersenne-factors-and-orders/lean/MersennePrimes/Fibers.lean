module

public import MersennePrimes.Components
public import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic

/-! The power map on all residues. No squarefreeness assumption is used. -/

public section
noncomputable section
namespace MersennePrimes
open Finset Function

/-- Count distinct nonzero values on all inputs. -/
@[expose] def supportSize (p d : ℕ) : ℕ :=
  Set.ncard {y : ZMod d | y ≠ 0 ∧ ∃ x : ZMod d, x ^ p = y}

@[expose] def outputs (p d : ℕ) [NeZero d] : Finset (ZMod d) :=
  univ.image (fun x : ZMod d ↦ x ^ p)

@[expose] def fiberSize (p : ℕ) {d : ℕ} [NeZero d] (y : ZMod d) : ℕ :=
  (univ.filter fun x : ZMod d ↦ x ^ p = y).card

theorem support_erase (p d : ℕ) [NeZero d] :
    supportSize p d = ((outputs p d).erase 0).card := by
  have he : {y : ZMod d | y ≠ 0 ∧ ∃ x : ZMod d, x ^ p = y} =
      (↑((outputs p d).erase 0) : Set (ZMod d)) := by
    ext y
    simp [outputs, and_comm]
  rw [supportSize, he, Set.ncard_coe_finset]

theorem support_add_one {p : ℕ} (hp : 0 < p) (d : ℕ) [NeZero d] :
    supportSize p d + 1 = (outputs p d).card := by
  rw [support_erase]
  exact card_erase_add_one (mem_image.mpr ⟨0, mem_univ _, zero_pow hp.ne'⟩)

theorem doubling_period {p d : ℕ} (hp : p.Prime) (hd : 1 < d) (h : d ∣ mersenne p)
    {x : ZMod d} (hx : x ≠ 0) : minimalPeriod ((2 : ZMod d) * ·) x = p := by
  have : Fact p.Prime := ⟨hp⟩
  apply minimalPeriod_eq_prime
  · change ((2 : ZMod d) * ·)^[p] x = x
    rw [mul_left_iterate_apply, (primitive_two hp hd h).pow_eq_one, one_mul]
  · change ¬ (2 : ZMod d) * x = x
    intro he
    apply hx
    linear_combination he

theorem fiber_ge_input {p d : ℕ} [NeZero d] (hp : p.Prime) (hd : 1 < d)
    (h : d ∣ mersenne p) {x : ZMod d} (hx : x ≠ 0) : p ≤ fiberSize p (x^p) := by
  have ht := doubling_period hp hd h hx
  let f (i : ℕ) := (2 : ZMod d) ^ i * x
  rw [fiberSize]
  conv_lhs => rw [← card_range p]
  apply card_le_card_of_injOn f
  · intro i _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    dsimp [f]
    rw [mul_pow, ← pow_mul, mul_comm i p, pow_mul,
      (primitive_two hp hd h).pow_eq_one, one_pow, one_mul]
  · intro i hi j hj hij
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    rw [← ht] at hi' hj'
    apply (iterate_eq_iterate_iff_of_lt_minimalPeriod hi' hj').mp
    simpa only [mul_left_iterate_apply] using hij

theorem fiber_ge {p d : ℕ} [NeZero d] (hp : p.Prime) (hd : 1 < d)
    (h : d ∣ mersenne p) {y : ZMod d} (hy : y ∈ (outputs p d).erase 0) :
    p ≤ fiberSize p y := by
  obtain ⟨hne, hy'⟩ := mem_erase.mp hy
  obtain ⟨x, _, rfl⟩ := mem_image.mp hy'
  have hx : x ≠ 0 := fun he ↦ hne (by rw [he, zero_pow hp.ne_zero])
  exact fiber_ge_input hp hd h hx

theorem fiber_total {p : ℕ} (hp : 0 < p) (d : ℕ) [NeZero d] :
    (∑ y ∈ (outputs p d).erase 0, fiberSize p y) + fiberSize p (0 : ZMod d) = d := by
  have h0 : (0 : ZMod d) ∈ outputs p d :=
    mem_image.mpr ⟨0, mem_univ _, zero_pow hp.ne'⟩
  rw [sum_erase_add _ _ h0]
  have ht := card_eq_sum_card_image (fun x : ZMod d ↦ x ^ p) univ
  rw [card_univ, ZMod.card] at ht
  exact ht.symm

theorem support_bound {p d : ℕ} (hp : p.Prime) (hd : 1 < d) (h : d ∣ mersenne p) :
    p * supportSize p d + 1 ≤ d := by
  have : NeZero d := ⟨by omega⟩
  have h0 : 1 ≤ fiberSize p (0 : ZMod d) := by
    apply Finset.card_pos.mpr
    exact ⟨0, mem_filter.mpr ⟨mem_univ _, zero_pow hp.ne_zero⟩⟩
  have ht : ∑ _y ∈ (outputs p d).erase 0, p ≤
      ∑ y ∈ (outputs p d).erase 0, fiberSize p y :=
    sum_le_sum fun _ hy ↦ fiber_ge hp hd h hy
  rw [sum_const, smul_eq_mul, mul_comm, ← support_erase] at ht
  exact (Nat.add_le_add ht h0).trans_eq (fiber_total hp.pos d)

theorem support_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : q ∣ mersenne p) :
    p * supportSize p q + 1 = q := by
  have : Fact q.Prime := ⟨hq⟩
  let G := (powMonoidHom p : (ZMod q)ˣ →* (ZMod q)ˣ).range
  let f : G → {y : ZMod q // y ≠ 0 ∧ ∃ x : ZMod q, x ^ p = y} := fun y ↦
    ⟨y.val.val, y.val.ne_zero, by
      obtain ⟨x, hx⟩ := MonoidHom.mem_range.mp y.prop
      exact ⟨x.val, congrArg Units.val hx⟩⟩
  have hi : Injective f := by
    intro a b hab
    exact Subtype.ext (Units.val_injective (congrArg Subtype.val hab))
  have hl : unitImage p q ≤ supportSize p q := Nat.card_le_card_of_injective f hi
  have hu := divisor_unit_image hp h
  rw [hq.primeFactors, card_singleton, pow_one, Nat.totient_prime hq] at hu
  have := Nat.mul_le_mul_left p hl
  have := support_bound hp hq.one_lt h
  have := hq.two_le
  omega

theorem support_coprime {p a b : ℕ} (hp : 0 < p) (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) :
    supportSize p (a*b) + 1 = (supportSize p a + 1) * (supportSize p b + 1) := by
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  have : NeZero (a*b) := ⟨by positivity⟩
  let e := ZMod.chineseRemainder hab
  have he : (outputs p (a*b)).image e = (outputs p a) ×ˢ (outputs p b) := by
    rw [outputs, image_image, outputs, outputs, ← prodMap_image_product]
    have hcomp : e ∘ (fun x : ZMod (a*b) ↦ x ^ p) =
        Prod.map (fun x : ZMod a ↦ x ^ p) (fun x : ZMod b ↦ x ^ p) ∘ e := by
      ext x <;> simp [map_pow]
    rw [hcomp, ← image_image, image_univ_of_surjective e.surjective, univ_product_univ]
  rw [support_add_one hp, support_add_one hp, support_add_one hp,
    ← card_image_of_injective _ e.injective, he, card_product]

end MersennePrimes
