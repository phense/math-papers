module

public import MersennePrimes.RadicalGalois
public import Mathlib.RingTheory.Frobenius
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! Reduction of the two generators and transfer of natural congruences. -/

public section
noncomputable section
namespace MersennePrimes
open NumberField IsDedekindDomain Finset

@[expose] def jointTest (n r q : ℕ) : Prop :=
  n ∣ q-1 ∧ (2 : ZMod q)^((q-1)/r) = 1

theorem jointTest_mul {m d r q : ℕ} (h : m.Coprime d) :
    jointTest (m*d) r q ↔ jointTest m r q ∧ d ∣ q-1 := by
  exact ⟨fun ⟨hu,hp⟩ ↦ ⟨⟨(dvd_mul_right m d).trans hu,hp⟩,(dvd_mul_left d m).trans hu⟩,
    fun ⟨⟨hm,hp⟩,hd⟩ ↦ ⟨h.mul_dvd_of_dvd_of_dvd hm hd,hp⟩⟩

theorem radicalReduction {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
    (f : R →+* S) {m : ℕ} {a b : R} (hm : (m:S) ≠ 0) (hb : f b ≠ 0)
    (hp : a^m = b^m) (he : f a = f b) : a = b := by
  have hc : (a-b) * ∑ i ∈ range m, a^i * b^(m-1-i) = 0 := by
    rw [(Commute.all a b).mul_geom_sum₂ m,hp,sub_self]
  rcases mul_eq_zero.mp hc with heq | h
  · exact sub_eq_zero.mp heq
  have hz := congrArg f h
  rw [RingHom.map_geom_sum₂,he,geom_sum₂_self,map_zero] at hz
  exact (mul_ne_zero hm (pow_ne_zero _ hb) hz).elim

theorem radicalChar {K : Type*} [Field K] [NumberField K] {q : ℕ} (hq : q.Prime)
    (P : Ideal (𝓞 K)) [P.IsPrime] [P.LiesOver (Ideal.span {(q:ℤ)})] :
    CharP (𝓞 K ⧸ P) q := by
  apply (CharP.charP_iff_prime_eq_zero hq).mpr
  have h := (P.mem_of_liesOver (Ideal.span {(q:ℤ)}) (q:ℤ)).mp (Ideal.mem_span_singleton_self _)
  have hc := (Ideal.Quotient.eq_zero_iff_mem (I := P)).mpr h
  simpa using hc

theorem radicalPower_transfer {S : Type*} [CommRing S] [Nontrivial S] {q : ℕ}
    (hq : q.Prime) [CharP S q] (u : ℕ) :
    (2:S)^u = 1 ↔ (2:ZMod q)^u = 1 := by
  let _ : Fact q.Prime := ⟨hq⟩
  let f := ZMod.castHom (dvd_refl q) S
  rw [← f.injective.eq_iff (a := (2:ZMod q)^u) (b := 1),map_pow,map_one]
  simp [← one_add_one_eq_two]

end MersennePrimes
