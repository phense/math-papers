module

public import MersennePrimes.Roots
public import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic

/-!
Each distinct prime divisor supplies one independent cycle, regardless of
multiplicity. Work on all divisors so that the induction follows the CRT.
-/

public section
noncomputable section
namespace MersennePrimes

theorem order_dvd_totient {p d : ℕ} (hp : p.Prime) (hd : 1 < d) (h : d ∣ mersenne p) :
    p ∣ d.totient := by
  have hr := primitive_two hp hd h
  obtain ⟨u, hu⟩ := hr.isUnit hp.ne_zero
  apply hr.dvd_of_pow_eq_one
  rw [← hu, ← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one]

theorem two_mul_dvd_sub_one {p q : ℕ} (hp : p.Prime) (ho : Odd p) (hq : q.Prime)
    (h : q ∣ mersenne p) : 2*p ∣ q-1 := by
  rw [← Nat.totient_prime hq]
  have hodd := (mersenne_odd.mpr hp.ne_zero).of_dvd_nat h
  have hgt : 2 < q := lt_of_le_of_ne hq.two_le (hodd.ne_two_of_dvd_nat dvd_rfl).symm
  exact ho.coprime_two_left.mul_dvd_of_dvd_of_dvd
    (even_iff_two_dvd.mp (Nat.totient_even hgt)) (order_dvd_totient hp hq.one_lt h)

theorem roots_coprime (p : ℕ) {a b : ℕ} (h : a.Coprime b) :
    Nat.card (rootsOfUnity p (ZMod (a*b))) =
      Nat.card (rootsOfUnity p (ZMod a)) * Nat.card (rootsOfUnity p (ZMod b)) := by
  let e := (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans .prodUnits
  let f : rootsOfUnity p (ZMod (a*b)) ≃
      {z : (ZMod a)ˣ × (ZMod b)ˣ // z.1 ^ p = 1 ∧ z.2 ^ p = 1} :=
    e.toEquiv.subtypeEquiv (fun u ↦ by
      change u ^ p = 1 ↔ (e u).1 ^ p = 1 ∧ (e u).2 ^ p = 1
      rw [← e.injective.eq_iff, map_pow, map_one, Prod.ext_iff]
      rfl)
  rw [← Nat.card_prod]
  exact Nat.card_congr (f.trans (Equiv.subtypeProdEquivProd
    (p := fun u : (ZMod a)ˣ ↦ u ^ p = 1) (q := fun u : (ZMod b)ˣ ↦ u ^ p = 1)))

/-- The formula includes 1 and all nonsquarefree divisors. -/
theorem divisor_roots {p d : ℕ} (hp : p.Prime) (h : d ∣ mersenne p) :
    Nat.card (rootsOfUnity p (ZMod d)) = p ^ d.primeFactors.card := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => exact False.elim ((mersenne_pos.mpr hp.pos).ne' (zero_dvd_iff.mp h))
  | one => rw [Nat.primeFactors_one, Finset.card_empty, pow_zero, Nat.card_unique]
  | prime_pow q e hq he =>
    have hqm : q ∣ mersenne p := dvd_trans (dvd_pow_self _ he.ne') h
    have hodd := (mersenne_odd.mpr hp.ne_zero).of_dvd_nat hqm
    have : NeZero (q^e) := ⟨pow_ne_zero _ hq.ne_zero⟩
    have := ZMod.isCyclic_units_of_prime_pow q hq (hodd.ne_two_of_dvd_nat dvd_rfl) e
    rw [Nat.primeFactors_prime_pow he.ne' hq, Finset.card_singleton, pow_one,
      rootsOfUnity_eq_ker, IsCyclic.card_powMonoidHom_ker, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
    exact Nat.gcd_eq_right (order_dvd_totient hp (one_lt_pow₀ hq.one_lt he.ne') h)
  | coprime a b _ _ hab ha hb =>
    rw [roots_coprime p hab, ha (dvd_of_mul_right_dvd h), hb (dvd_of_mul_left_dvd h),
      hab.primeFactors_mul, Finset.card_union_of_disjoint hab.disjoint_primeFactors, pow_add]

theorem rootCount_formula {p : ℕ} (hp : p.Prime) :
    rootCount p = p ^ (mersenne p).primeFactors.card :=
  divisor_roots hp dvd_rfl

/-- Count distinct powers among units without finding a primitive generator. -/
@[expose] def unitImage (p d : ℕ) : ℕ :=
  Nat.card (powMonoidHom p : (ZMod d)ˣ →* (ZMod d)ˣ).range

theorem divisor_unit_image {p d : ℕ} (hp : p.Prime) (h : d ∣ mersenne p) :
    p ^ d.primeFactors.card * unitImage p d = d.totient := by
  have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos h (mersenne_pos.mpr hp.pos)).ne'⟩
  rw [← divisor_roots hp h, rootsOfUnity_eq_ker, unitImage,
    Subgroup.card_ker_mul_card_range, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

theorem unit_weight {p : ℕ} (hp : p.Prime) :
    rootWeight p = ((p : ℝ) * unitImage p (mersenne p) / (mersenne p).totient)^2 := by
  have h : (rootCount p : ℝ) * unitImage p (mersenne p) = (mersenne p).totient := by
    exact_mod_cast (show rootCount p * unitImage p (mersenne p) = (mersenne p).totient by
      rw [rootCount_formula hp, divisor_unit_image hp dvd_rfl])
  have ht : (0 : ℝ) < (mersenne p).totient := by
    exact_mod_cast Nat.totient_pos.mpr (mersenne_pos.mpr hp.pos)
  have hi : (unitImage p (mersenne p) : ℝ) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h
    exact ht.ne h
  rw [rootWeight, ← h, mul_div_mul_right _ _ hi]

end MersennePrimes
