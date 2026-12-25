module

public import MersennePrimes.Gap
import all MersennePrimes.Distribution
import Mathlib.Tactic

/-! Exact ordered factorization on the composite cube-root survivors. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

theorem mem_survivors {p : ℕ} {x : ℝ} :
    p ∈ survivors x ↔ (p : ℝ) < x ∧ p.Prime ∧ mersenne p < (mersenne p).minFac ^ 3 := by
  simp [survivors, Nat.lt_ceil]

theorem mem_band {p : ℕ} {x : ℝ} :
    p ∈ band x ↔ (p : ℝ) < x ∧ p.Prime ∧ mersenne p < (mersenne p).minFac ^ 3 ∧
       (mersenne p).minFac^2 ≤ mersenne p := by
  simp [band, mem_survivors, and_assoc]

theorem minFac_pair {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hle : q ≤ r) :
    (q*r).minFac = q := by
  have hp := Nat.minFac_prime (one_lt_mul_of_lt_of_le hq.one_lt hr.one_le).ne'
  rcases hp.dvd_mul.mp (Nat.minFac_dvd (q*r)) with h | h
  · exact (Nat.prime_dvd_prime_iff_eq hp hq).mp h
  · have he := (Nat.prime_dvd_prime_iff_eq hp hr).mp h
    have hu := Nat.minFac_le_of_dvd hq.two_le (dvd_mul_right q r)
    omega

/-- An arithmetic pair does not include any bound on the exponent. -/
@[expose] def OrderedPair (p q r : ℕ) : Prop :=
  q.Prime ∧ r.Prime ∧ q < r ∧ q*r = mersenne p ∧ mersenne p < q^3

theorem orderedPair_least {p q r : ℕ} (h : OrderedPair p q r) :
    (mersenne p).minFac = q := by
  obtain ⟨hq,hr,hlt,he,_⟩ := h
  rw [← he, minFac_pair hq hr hlt.le]

theorem orderedPair_unique {p q r q' r' : ℕ}
    (h : OrderedPair p q r) (h' : OrderedPair p q' r') : q = q' ∧ r = r' := by
  have he := (orderedPair_least h).symm.trans (orderedPair_least h')
  subst q'
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left h.1.pos (h.2.2.2.1.trans h'.2.2.2.1.symm)⟩

theorem band_composite {p : ℕ} {x : ℝ} (h : p ∈ band x) : ¬ (mersenne p).Prime := by
  intro hm
  have hl := (mem_band.mp h).2.2.2
  rw [hm.minFac_eq] at hl
  have := hm.one_lt
  nlinarith

theorem band_has_pair {p : ℕ} {x : ℝ} (h : p ∈ band x) :
    ∃ r : ℕ, OrderedPair p (mersenne p).minFac r := by
  obtain ⟨_,hp,hcube,hsq⟩ := mem_band.mp h
  let q := (mersenne p).minFac
  have hq : q.Prime := Nat.minFac_prime (one_lt_mersenne.mpr hp.one_lt).ne'
  have hd : q ∣ mersenne p := Nat.minFac_dvd _
  obtain ⟨r,he⟩ := hd
  have hl : q ≤ r := by
    apply Nat.le_of_mul_le_mul_left _ hq.pos
    exact (pow_two q).symm.le.trans (hsq.trans_eq he)
  have hr1 := hq.one_lt.trans_le hl
  have hu : r < q^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := q)
    rw [← he, ← pow_succ']
    exact hcube
  have hr : r.Prime := by
    by_contra hn
    have hmin : q ≤ r.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hr1.ne').two_le
      ((Nat.minFac_dvd r).trans (show r ∣ mersenne p by rw [he]; exact dvd_mul_left _ _))
    exact hu.not_ge ((Nat.pow_le_pow_left hmin 2).trans (Nat.minFac_sq_le_self (by omega) hn))
  have hlt : q < r := by
    apply lt_of_le_of_ne hl
    intro heq
    have ho := (mersenne_odd.mpr hp.ne_zero).of_dvd_nat
      (show q ∣ mersenne p from Nat.minFac_dvd _)
    apply no_power hp.one_lt hq.one_lt (by decide : 1 < 2) ho
    rw [pow_two]
    exact (congrArg (q * ·) heq).trans he.symm
  exact ⟨r,hq,hr,hlt,he.symm,hcube⟩

theorem orderedPair_band {p q r : ℕ} {x : ℝ} (hp : p.Prime) (hx : (p : ℝ) < x)
    (h : OrderedPair p q r) : p ∈ band x := by
  rw [mem_band, orderedPair_least h]
  refine ⟨hx,hp,h.2.2.2.2,?_⟩
  exact (pow_two q).le.trans ((Nat.mul_le_mul_left q h.2.2.1.le).trans_eq h.2.2.2.1)

theorem band_iff_unique_pair {p : ℕ} {x : ℝ} :
    p ∈ band x ↔ (p : ℝ) < x ∧ p.Prime ∧ ∃! qr : ℕ × ℕ, OrderedPair p qr.1 qr.2 := by
  constructor
  · intro h
    obtain ⟨r,hr⟩ := band_has_pair h
    refine ⟨(mem_band.mp h).1,(mem_band.mp h).2.1,⟨_,r⟩,hr,?_⟩
    intro qr hqr
    exact Prod.ext (orderedPair_unique hqr hr).1 (orderedPair_unique hqr hr).2
  · rintro ⟨hx,hp,⟨⟨q,r⟩,h,_⟩⟩
    exact orderedPair_band hp hx h

theorem odd_divisor_coefficient {p q : ℕ} (hp : p.Prime) (ho : Odd p) (hq : q.Prime)
    (h : q ∣ mersenne p) : ∃ a : ℕ, 0 < a ∧ q = 2*a*p+1 := by
  obtain ⟨a,ha⟩ := two_mul_dvd_sub_one hp ho hq h
  have hq1 := hq.one_lt
  refine ⟨a, ?_, ?_⟩
  · by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at ha
    omega
  · rw [show 2*a*p = 2*p*a by ring, ← ha]
    omega

theorem pair_equation {p : ℕ} (hp : 0 < p) (a b : ℕ) :
    (2*a*p+1)*(2*b*p+1) = mersenne p ↔ p*(a+b+2*p*a*b)+1 = 2^(p-1) := by
  have he : mersenne p + 1 = 2 * 2^(p-1) := by
    rw [succ_mersenne, ← pow_succ', Nat.sub_add_cancel hp]
  constructor <;> intro h <;> nlinarith only [he,h]

theorem band_coefficients {p : ℕ} {x : ℝ} (hp : p ∈ band x) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ OrderedPair p (2*a*p+1) (2*b*p+1) ∧
      a+b+2*p*a*b = (2^(p-1)-1)/p ∧ a+b ≡ (2^(p-1)-1)/p [MOD 2*p] := by
  obtain ⟨r,hr⟩ := band_has_pair hp
  have hp' := (mem_band.mp hp).2.1
  have ho : Odd p := hp'.eq_two_or_odd'.resolve_left
    (by have := composite_exponent_ge hp' (band_composite hp); omega)
  obtain ⟨a,ha,he⟩ := odd_divisor_coefficient hp' ho hr.1 (Nat.minFac_dvd _)
  obtain ⟨b,_,he'⟩ := odd_divisor_coefficient hp' ho hr.2.1
    (show r ∣ mersenne p from hr.2.2.2.1 ▸ dvd_mul_left _ _)
  have hl := hr.2.2.1
  rw [he, he'] at hr hl
  have hab : a < b := by
    by_contra! hle
    exact hl.not_ge (Nat.add_le_add_right (Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 hle)) _)
  have heq := (pair_equation hp'.pos a b).mp hr.2.2.2.1
  have hdiv : a+b+2*p*a*b = (2^(p-1)-1)/p := by
    rw [← heq, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hp'.pos]
  refine ⟨a,b,ha,hab,hr,hdiv,?_⟩
  rw [← hdiv]
  exact (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by
    rw [Nat.add_sub_cancel_left]
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)

end MersennePrimes
