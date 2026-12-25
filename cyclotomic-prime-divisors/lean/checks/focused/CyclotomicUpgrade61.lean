module

public import checks.focused.GoldfeldPrimeSupply
public import MersennePrimes.PrimitiveCutoff
public import MersennePrimes.AuriTriple
public import MersennePrimes.AuriOrder
public import MersennePrimes.RoughMinus
public import MersennePrimes.RoughPrimePower
public import MersennePrimes.IntrinsicIndex
import Mathlib.Tactic

/-!
# Unconditional `X ^ (61 / 100)` Normalized Cyclotomic Prime-Factor Upgrade

This module upgrades `MersennePrimes.primitiveClass_false` and
`MersennePrimes.primitiveClass_true` from `X ^ (1 / 2 + δ)` to the unconditional
bound

```lean
∀ᶠ X : ℝ in Filter.atTop, ∀ b : Bool,
  X ^ ((61 : ℝ) / 100) < ((primitiveClass b X).card : ℝ)
```

strictly surpassing Pomerance's `3 / 5` exponent (*J. Number Theory* 276, 2025,
Theorem 1) while simultaneously proving the stronger `ω(ψ_m) ≥ 2` (`m % 8 ≠ 4`)
and `ω(ψ_m) ≥ 3` (`m % 8 = 4`) prime-factor bounds unconditionally (without `abc`,
and using only standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`).

We also record the clean algebraic dual criterion
`dual_primeOrder_allPrime_refutation` connecting primes `q ≤ x` of prime binary
order to composite Mersenne numbers.
-/

public section
noncomputable section

namespace MersennePrimes.CyclotomicUpgrade61

open Real Finset Filter MersennePrimes MersennePrimes.Goldfeld
open scoped Classical Topology

/-! ### 1. Elementary Numerical & Combinatorial Helpers -/

private lemma sixtyOne03_lt_goldfeld :
    (6103 : ℝ) / 10000 < 1 - (1 / 2) * Real.exp (-1 / 4) := by
  have hsum : (∑ i ∈ Finset.range 4, ((1 / 4 : ℝ) ^ i) / (i.factorial : ℝ)) ≤ Real.exp (1 / 4) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 4
  have hge : (493 : ℝ) / 384 ≤ Real.exp (1 / 4) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum ⊢
    exact hsum
  have hinv : Real.exp (-1 / 4) ≤ 384 / 493 := by
    rw [show (-1 / 4 : ℝ) = -(1 / 4) by norm_num, Real.exp_neg]
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 493 / 384) hge
    norm_num at h
    exact h
  linarith

private lemma primeFactors_mersenne_card_le {u : ℕ} (hu : 1 ≤ u) :
    (mersenne u).primeFactors.card ≤ u := by
  have hpos : 0 < mersenne u := mersenne_pos.mpr (by omega)
  have hpow : 2 ^ (mersenne u).primeFactors.card ≤ mersenne u := by
    calc 2 ^ (mersenne u).primeFactors.card
        = ∏ _p ∈ (mersenne u).primeFactors, 2 := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ (mersenne u).primeFactors, p :=
          Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ mersenne u := Nat.le_of_dvd hpos (Nat.prod_primeFactors_dvd (mersenne u))
  have hlt : mersenne u < 2 ^ u := by
    unfold mersenne
    have : 1 ≤ 2 ^ u := Nat.one_le_pow u 2 (by decide)
    omega
  have hlt2 : 2 ^ (mersenne u).primeFactors.card < 2 ^ u := hpow.trans_lt hlt
  exact ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt2).le

private lemma card_dvd_sub_one_le {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    ((Finset.Icc 1 N).filter fun q : ℕ ↦ 2 ≤ q ∧ m ∣ q - 1).card ≤ N / m := by
  set S := (Finset.Icc 1 N).filter fun q : ℕ ↦ 2 ≤ q ∧ m ∣ q - 1
  have hinj : Set.InjOn (fun q : ℕ ↦ (q - 1) / m) (S : Set ℕ) := by
    intro q₁ hq₁ q₂ hq₂ heq
    dsimp only at heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq₁)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq₂)).2
    have h1' : (q₁ - 1) / m * m = q₁ - 1 := Nat.div_mul_cancel h1.2
    have h2' : (q₂ - 1) / m * m = q₂ - 1 := Nat.div_mul_cancel h2.2
    have h12 : q₁ - 1 = q₂ - 1 := by rw [← h1', ← h2', heq]
    omega
  have hsub : S.image (fun q : ℕ ↦ (q - 1) / m) ⊆ Finset.Icc 1 (N / m) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨q, hq, rfl⟩
    rcases Finset.mem_filter.mp hq with ⟨hqI, hq2, hmd⟩
    have hqN : q ≤ N := (Finset.mem_Icc.mp hqI).2
    have hpos : 1 ≤ (q - 1) / m := by
      have : m ≤ q - 1 := Nat.le_of_dvd (by omega) hmd
      exact Nat.div_pos this (by omega)
    exact Finset.mem_Icc.mpr ⟨hpos, Nat.div_le_div_right (by omega)⟩
  calc S.card
      = (S.image (fun q : ℕ ↦ (q - 1) / m)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 (N / m)).card := Finset.card_le_card hsub
    _ = N / m := by simp

private lemma card_dvd_sub_one_le_real {m : ℕ} (hm : 1 ≤ m) {X : ℝ} (hX : 0 ≤ X) :
    (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ 2 ≤ q ∧ m ∣ q - 1).card : ℝ) ≤ X / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  calc (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ 2 ≤ q ∧ m ∣ q - 1).card : ℝ)
      ≤ ((⌊X⌋₊ / m : ℕ) : ℝ) := Nat.cast_le.mpr (card_dvd_sub_one_le hm ⌊X⌋₊)
    _ ≤ (⌊X⌋₊ : ℝ) / (m : ℝ) := Nat.cast_div_le
    _ ≤ X / (m : ℝ) := div_le_div_of_nonneg_right (Nat.floor_le hX) hm_pos.le

private lemma sum_Icc_inv_sq_le {b N : ℕ} (hb : 1 ≤ b) :
    (∑ l ∈ Finset.Icc (b + 1) N, (1 : ℝ) / ((l : ℝ) ^ 2)) ≤ 1 / (b : ℝ) := by
  by_cases hN : b + 1 ≤ N
  · have htele : (∑ l ∈ Finset.Icc (b + 1) N, (1 / ((l : ℝ) - 1) - 1 / (l : ℝ))) =
        1 / (b : ℝ) - 1 / (N : ℝ) := by
      induction N, hN using Nat.le_induction with
      | base =>
        simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_add, Nat.cast_one,
          add_sub_cancel_right]
      | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega : b + 1 ≤ k + 1), ih]
        push_cast; ring
    have hle : ∀ l ∈ Finset.Icc (b + 1) N,
        (1 : ℝ) / ((l : ℝ) ^ 2) ≤ 1 / ((l : ℝ) - 1) - 1 / (l : ℝ) := fun l hl ↦ by
      have hl1 : b + 1 ≤ l := (Finset.mem_Icc.mp hl).1
      have hlR : (2 : ℝ) ≤ l := by exact_mod_cast (by omega : 2 ≤ l)
      have h1 : (0 : ℝ) < (l : ℝ) - 1 := by linarith
      have h2 : (0 : ℝ) < (l : ℝ) := by linarith
      have heq : 1 / ((l : ℝ) - 1) - 1 / (l : ℝ) = 1 / (((l : ℝ) - 1) * (l : ℝ)) := by
        field_simp; ring
      rw [heq]
      exact one_div_le_one_div_of_le (mul_pos h1 h2) (by nlinarith)
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    calc (∑ l ∈ Finset.Icc (b + 1) N, (1 : ℝ) / ((l : ℝ) ^ 2))
        ≤ ∑ l ∈ Finset.Icc (b + 1) N, (1 / ((l : ℝ) - 1) - 1 / (l : ℝ)) :=
          Finset.sum_le_sum hle
      _ = 1 / (b : ℝ) - 1 / (N : ℝ) := htele
      _ ≤ 1 / (b : ℝ) := by linarith [div_pos zero_lt_one hN_pos]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity

private lemma one_sub_mul_le_pow_real {x : ℝ} (hx1 : x ≤ 1) (k : ℕ) :
    1 - (k : ℝ) * x ≤ (1 - x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul : (1 - (k : ℝ) * x) * (1 - x) ≤ (1 - x) ^ k * (1 - x) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (k : ℝ) * x ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)
    linarith [show (1 - (k : ℝ) * x) * (1 - x) = 1 - ((k : ℝ) + 1) * x + (k : ℝ) * x ^ 2 by ring]

/-! ### 2. Reusable Exception-Count Bounds on `goldfeldPrimes` -/

private lemma nonSquarefree_count_le {M u₀ k₀ : ℕ} {α X : ℝ}
    (hX : 1 ≤ X) (hb : 1 ≤ ⌊(Real.log X) ^ 2⌋₊)
    (hk₀_dvd : ∀ q ∈ goldfeldPrimes M u₀ α X, k₀ ∣ q - 1 ∧ 0 < (q - 1) / k₀)
    (hk₀_rough : ∀ q ∈ goldfeldPrimes M u₀ α X, ∀ l : ℕ, l.Prime → l ∣ (q - 1) / k₀ →
      ⌊(Real.log X) ^ 2⌋₊ < l) :
    (((goldfeldPrimes M u₀ α X).filter fun q ↦ ¬ Squarefree ((q - 1) / k₀)).card : ℝ) ≤
      X / (⌊(Real.log X) ^ 2⌋₊ : ℝ) := by
  set b := ⌊(Real.log X) ^ 2⌋₊
  set Bad := (goldfeldPrimes M u₀ α X).filter fun q ↦ ¬ Squarefree ((q - 1) / k₀)
  have hsub : Bad ⊆ (Finset.Icc (b + 1) ⌊X⌋₊).biUnion fun l ↦
      (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ 2 ≤ q ∧ l ^ 2 ∣ q - 1 := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqG, hnsq⟩
    have hqG' := Finset.mem_filter.mp hqG
    have hqI := hqG'.1
    have hqP := hqG'.2.1
    have ⟨hkd, hkpos⟩ := hk₀_dvd q hqG
    have hex : ∃ l : ℕ, l.Prime ∧ l * l ∣ (q - 1) / k₀ := by
      by_contra hno
      push Not at hno
      apply hnsq
      exact Nat.squarefree_iff_prime_squarefree.mpr fun p hp hd ↦ hno p hp hd
    rcases hex with ⟨l, hlP, hll⟩
    have hlb : b < l := hk₀_rough q hqG l hlP ((dvd_mul_right l l).trans hll)
    have hl2 : l ^ 2 ∣ q - 1 := by
      rw [sq]
      exact hll.trans (Nat.div_dvd_of_dvd hkd)
    have hl_le : l ≤ ⌊X⌋₊ := by
      have hqle : q ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hqI).2
      have h1 : l ≤ q - 1 := Nat.le_of_dvd (by have := hqP.two_le; omega) ((dvd_pow_self l (by decide)).trans hl2)
      omega
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_Icc.mpr ⟨by omega, hl_le⟩,
      Finset.mem_filter.mpr ⟨hqI, hqP.two_le, hl2⟩⟩
  have hcard : (Bad.card : ℝ) ≤
      ∑ l ∈ Finset.Icc (b + 1) ⌊X⌋₊, X / ((l : ℝ) ^ 2) := by
    calc (Bad.card : ℝ)
        ≤ (((Finset.Icc (b + 1) ⌊X⌋₊).biUnion fun l ↦
            (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ 2 ≤ q ∧ l ^ 2 ∣ q - 1).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ ∑ l ∈ Finset.Icc (b + 1) ⌊X⌋₊,
            (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ 2 ≤ q ∧ l ^ 2 ∣ q - 1).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ l ∈ Finset.Icc (b + 1) ⌊X⌋₊, X / ((l : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hl1 : 1 ≤ l ^ 2 := by
            have := (Finset.mem_Icc.mp hl).1
            exact one_le_pow₀ (by omega)
          simpa only [Nat.cast_pow] using card_dvd_sub_one_le_real hl1 (by linarith)
  calc (Bad.card : ℝ)
      ≤ ∑ l ∈ Finset.Icc (b + 1) ⌊X⌋₊, X / ((l : ℝ) ^ 2) := hcard
    _ = X * ∑ l ∈ Finset.Icc (b + 1) ⌊X⌋₊, (1 : ℝ) / ((l : ℝ) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ ≤ X * (1 / (b : ℝ)) := mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le hb) (by linarith)
    _ = X / (b : ℝ) := by ring

private lemma not_dvd_order_count_le {M u₀ : ℕ} {α X : ℝ}
    (h2M : 2 ∣ M) (hcop : u₀.Coprime M) (hX : 1 ≤ X) :
    (((goldfeldPrimes M u₀ α X).filter fun q ↦
        ¬ ∃ P : ℕ, P.Prime ∧ P ∣ factorOrder q ∧ X ^ α < (P : ℝ)).card : ℝ) ≤
      X ^ (2 - 2 * α) := by
  have hX_pos : 0 < X := by linarith
  set U := ⌊X ^ (1 - α)⌋₊
  set Bad := (goldfeldPrimes M u₀ α X).filter fun q ↦
      ¬ ∃ P : ℕ, P.Prime ∧ P ∣ factorOrder q ∧ X ^ α < (P : ℝ)
  have hsub : Bad ⊆ (Finset.Icc 1 U).biUnion fun u ↦ (mersenne u).primeFactors := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqG, hnoP⟩
    rcases Finset.mem_filter.mp hqG with ⟨hqI, hqP, hqM, _, ⟨P, hPP, hPdvd, hPlt⟩⟩
    have hq_odd : Odd q := by
      have hu0_odd : u₀ % 2 = 1 := by
        have h2u : Nat.Coprime u₀ 2 := hcop.coprime_dvd_right h2M
        have : ¬ 2 ∣ u₀ := fun h ↦ by
          have := Nat.eq_one_of_dvd_coprimes h2u h dvd_rfl; omega
        omega
      have hqm2 : q % 2 = u₀ % 2 := by
        obtain ⟨t, ht⟩ := h2M
        have h1 : q % 2 = (q % (2 * t)) % 2 := (Nat.mod_mul_right_mod q 2 t).symm
        have h2 : u₀ % 2 = (u₀ % (2 * t)) % 2 := (Nat.mod_mul_right_mod u₀ 2 t).symm
        rw [h1, h2, ← ht, hqM]
      exact Nat.odd_iff.mpr (by omega)
    have hord_dvd : factorOrder q ∣ q - 1 := factorOrder_dvd_predecessor hqP hq_odd
    have hord_pos : 0 < factorOrder q := Nat.pos_of_dvd_of_pos hord_dvd (by have := hqP.two_le; omega)
    have hPndvd : ¬ P ∣ factorOrder q := fun h ↦ hnoP ⟨P, hPP, h, hPlt⟩
    have hPcop : P.Coprime (factorOrder q) := hPP.coprime_iff_not_dvd.mpr hPndvd
    have hmul_dvd : P * factorOrder q ∣ q - 1 := hPcop.mul_dvd_of_dvd_of_dvd hPdvd hord_dvd
    have hmul_le : ((P * factorOrder q : ℕ) : ℝ) ≤ X := by
      have h1 : P * factorOrder q ≤ q - 1 := Nat.le_of_dvd (by have := hqP.two_le; omega) hmul_dvd
      have h2 : q ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hqI).2
      exact (Nat.cast_le.mpr (by omega : P * factorOrder q ≤ ⌊X⌋₊)).trans (Nat.floor_le (by linarith))
    have hord_le : (factorOrder q : ℝ) ≤ X ^ (1 - α) := by
      rw [Nat.cast_mul] at hmul_le
      have hP_pos : (0 : ℝ) < P := by exact_mod_cast hPP.pos
      have h1 : (factorOrder q : ℝ) ≤ X / (P : ℝ) := (le_div_iff₀ hP_pos).mpr (by linarith)
      have h2 : X / (P : ℝ) ≤ X / X ^ α :=
        div_le_div_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hX_pos α) hPlt.le
      have h3 : X / X ^ α = X ^ (1 - α) := by
        rw [sub_eq_add_neg, Real.rpow_add hX_pos, Real.rpow_one, Real.rpow_neg hX_pos.le, div_eq_mul_inv]
      linarith
    have hq_mem : q ∈ (mersenne (factorOrder q)).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hqP, factorOrder_dvd.mp dvd_rfl, (mersenne_pos.mpr hord_pos).ne'⟩
    exact Finset.mem_biUnion.mpr ⟨factorOrder q, Finset.mem_Icc.mpr ⟨hord_pos, Nat.le_floor hord_le⟩, hq_mem⟩
  have hcard : (Bad.card : ℝ) ≤ (U : ℝ) * (U : ℝ) := by
    have h1 : Bad.card ≤ ∑ u ∈ Finset.Icc 1 U, (mersenne u).primeFactors.card :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∑ u ∈ Finset.Icc 1 U, (mersenne u).primeFactors.card ≤ ∑ _u ∈ Finset.Icc 1 U, U :=
      Finset.sum_le_sum fun u hu ↦
        (primeFactors_mersenne_card_le (Finset.mem_Icc.mp hu).1).trans (Finset.mem_Icc.mp hu).2
    have h3 : ∑ _u ∈ Finset.Icc 1 U, U = U * U := by simp
    exact_mod_cast h1.trans (h2.trans_eq h3)
  have hU_le : (U : ℝ) ≤ X ^ (1 - α) := Nat.floor_le (by positivity)
  calc (Bad.card : ℝ)
      ≤ (U : ℝ) * (U : ℝ) := hcard
    _ ≤ X ^ (1 - α) * X ^ (1 - α) :=
        mul_le_mul hU_le hU_le (Nat.cast_nonneg U) (by positivity)
    _ = X ^ (2 - 2 * α) := by rw [← Real.rpow_add hX_pos]; ring_nf

private lemma intrinsic_count_le {M u₀ : ℕ} {α X : ℝ}
    (h2M : 2 ∣ M) (hcop : u₀.Coprime M) (hX : 1 ≤ X) :
    (((goldfeldPrimes M u₀ α X).filter fun q ↦
        (∃ P : ℕ, P.Prime ∧ P ∣ factorOrder q ∧ X ^ α < (P : ℝ)) ∧
        (∃ p : ℕ, intrinsicIndex (factorOrder q) p)).card : ℝ) ≤
      X ^ (2 - 2 * α) := by
  have hX_pos : 0 < X := by linarith
  set U := ⌊X ^ (1 - α)⌋₊
  set Bad := (goldfeldPrimes M u₀ α X).filter fun q ↦
      (∃ P : ℕ, P.Prime ∧ P ∣ factorOrder q ∧ X ^ α < (P : ℝ)) ∧
      (∃ p : ℕ, intrinsicIndex (factorOrder q) p)
  have hsub : Bad ⊆ (Finset.Icc 1 U).biUnion fun u ↦
      ((mersenne u).primeFactors.filter fun p : ℕ ↦ X ^ α < (p : ℝ)).biUnion fun p ↦
        (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ 2 ≤ q ∧ p * u ∣ q - 1 := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqG, ⟨P, hPP, hPdvd, hPlt⟩, ⟨p, hint⟩⟩
    rcases Finset.mem_filter.mp hqG with ⟨hqI, hqP, hqM, _, _⟩
    have hq_odd : Odd q := by
      have hu0_odd : u₀ % 2 = 1 := by
        have h2u : Nat.Coprime u₀ 2 := hcop.coprime_dvd_right h2M
        have : ¬ 2 ∣ u₀ := fun h ↦ by
          have := Nat.eq_one_of_dvd_coprimes h2u h dvd_rfl; omega
        omega
      have hqm2 : q % 2 = u₀ % 2 := by
        obtain ⟨t, ht⟩ := h2M
        have h1 : q % 2 = (q % (2 * t)) % 2 := (Nat.mod_mul_right_mod q 2 t).symm
        have h2 : u₀ % 2 = (u₀ % (2 * t)) % 2 := (Nat.mod_mul_right_mod u₀ 2 t).symm
        rw [h1, h2, ← ht, hqM]
      exact Nat.odd_iff.mpr (by omega)
    have hPp : P ≤ p := intrinsicIndex_max hint hPP hPdvd
    have hplt : X ^ α < (p : ℝ) := hPlt.trans_le (Nat.cast_le.mpr hPp)
    rcases hint with ⟨hpP, hpOdd, j, hj, hord_eq⟩
    set u := factorOrder p
    have hu_pos : 0 < u :=
      Nat.pos_of_dvd_of_pos (factorOrder_dvd_predecessor hpP hpOdd) (by have := hpP.two_le; omega)
    have hpu_dvd : p * u ∣ q - 1 := by
      have h1 : p * u ∣ p ^ j * u := mul_dvd_mul_right (dvd_pow_self p hj.ne') u
      exact (h1.trans (hord_eq ▸ dvd_rfl)).trans (factorOrder_dvd_predecessor hqP hq_odd)
    have hpu_le : ((p * u : ℕ) : ℝ) ≤ X := by
      have h1 : p * u ≤ q - 1 := Nat.le_of_dvd (by have := hqP.two_le; omega) hpu_dvd
      have h2 : q ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hqI).2
      exact (Nat.cast_le.mpr (by omega : p * u ≤ ⌊X⌋₊)).trans (Nat.floor_le (by linarith))
    have hu_le : (u : ℝ) ≤ X ^ (1 - α) := by
      rw [Nat.cast_mul] at hpu_le
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpP.pos
      have h1 : (u : ℝ) ≤ X / (p : ℝ) := (le_div_iff₀ hp_pos).mpr (by linarith)
      have h2 : X / (p : ℝ) ≤ X / X ^ α :=
        div_le_div_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hX_pos α) hplt.le
      have h3 : X / X ^ α = X ^ (1 - α) := by
        rw [sub_eq_add_neg, Real.rpow_add hX_pos, Real.rpow_one, Real.rpow_neg hX_pos.le, div_eq_mul_inv]
      linarith
    have hp_mem : p ∈ (mersenne u).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hpP, factorOrder_dvd.mp dvd_rfl, (mersenne_pos.mpr hu_pos).ne'⟩
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_Icc.mpr ⟨hu_pos, Nat.le_floor hu_le⟩,
      Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hp_mem, hplt⟩,
        Finset.mem_filter.mpr ⟨hqI, hqP.two_le, hpu_dvd⟩⟩⟩
  have hinner : ∀ u ∈ Finset.Icc 1 U,
      ((((mersenne u).primeFactors.filter fun p : ℕ ↦ X ^ α < (p : ℝ)).biUnion fun p ↦
          (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ 2 ≤ q ∧ p * u ∣ q - 1).card : ℝ) ≤
        X ^ (1 - α) := by
    intro u hu
    have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
    have hu_pos : (0 : ℝ) < u := by exact_mod_cast hu1
    set Pu := (mersenne u).primeFactors.filter fun p : ℕ ↦ X ^ α < (p : ℝ)
    have h1 : ((Pu.biUnion fun p ↦
          (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ 2 ≤ q ∧ p * u ∣ q - 1).card : ℝ) ≤
        ∑ p ∈ Pu, (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ 2 ≤ q ∧ p * u ∣ q - 1).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h2 : (∑ p ∈ Pu, (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ 2 ≤ q ∧ p * u ∣ q - 1).card : ℝ)) ≤
        ∑ _p ∈ Pu, X ^ (1 - α) / (u : ℝ) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hpP := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hplt := (Finset.mem_filter.mp hp).2
      have hcard_p := card_dvd_sub_one_le_real (Nat.mul_pos hpP.pos hu1) (by linarith : 0 ≤ X)
      rw [Nat.cast_mul] at hcard_p
      refine hcard_p.trans ?_
      have hdenom : X ^ α * (u : ℝ) ≤ (p : ℝ) * (u : ℝ) :=
        mul_le_mul_of_nonneg_right hplt.le hu_pos.le
      have hdiv : X / ((p : ℝ) * (u : ℝ)) ≤ X / (X ^ α * (u : ℝ)) :=
        div_le_div_of_nonneg_left (by linarith) (mul_pos (Real.rpow_pos_of_pos hX_pos α) hu_pos) hdenom
      have heq : X / (X ^ α * (u : ℝ)) = X ^ (1 - α) / (u : ℝ) := by
        rw [← div_div, show X / X ^ α = X ^ (1 - α) by
          rw [sub_eq_add_neg, Real.rpow_add hX_pos, Real.rpow_one, Real.rpow_neg hX_pos.le, div_eq_mul_inv]]
      exact hdiv.trans_eq heq
    have hPu_le : (Pu.card : ℝ) ≤ (u : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (primeFactors_mersenne_card_le hu1)
    calc ((Pu.biUnion fun p ↦
            (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ 2 ≤ q ∧ p * u ∣ q - 1).card : ℝ)
        ≤ ∑ _p ∈ Pu, X ^ (1 - α) / (u : ℝ) := h1.trans h2
      _ = (Pu.card : ℝ) * (X ^ (1 - α) / (u : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (u : ℝ) * (X ^ (1 - α) / (u : ℝ)) :=
          mul_le_mul_of_nonneg_right hPu_le (by positivity)
      _ = X ^ (1 - α) := by field_simp
  have houter : (Bad.card : ℝ) ≤ ∑ _u ∈ Finset.Icc 1 U, X ^ (1 - α) := by
    calc (Bad.card : ℝ)
        ≤ (((Finset.Icc 1 U).biUnion fun u ↦
            ((mersenne u).primeFactors.filter fun p : ℕ ↦ X ^ α < (p : ℝ)).biUnion fun p ↦
              (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ 2 ≤ q ∧ p * u ∣ q - 1).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ ∑ u ∈ Finset.Icc 1 U,
            ((((mersenne u).primeFactors.filter fun p : ℕ ↦ X ^ α < (p : ℝ)).biUnion fun p ↦
              (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ 2 ≤ q ∧ p * u ∣ q - 1).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ Finset.Icc 1 U, X ^ (1 - α) := Finset.sum_le_sum hinner
  have hU_le : (U : ℝ) ≤ X ^ (1 - α) := Nat.floor_le (by positivity)
  calc (Bad.card : ℝ)
      ≤ ∑ _u ∈ Finset.Icc 1 U, X ^ (1 - α) := houter
    _ = (U : ℝ) * X ^ (1 - α) := by simp
    _ ≤ X ^ (1 - α) * X ^ (1 - α) := mul_le_mul_of_nonneg_right hU_le (by positivity)
    _ = X ^ (2 - 2 * α) := by rw [← Real.rpow_add hX_pos]; ring_nf

/-! ### 3. Injectivity & Fiber Lower Bound for `primitiveValue ∘ factorOrder` -/

private lemma primitiveValue_eq_cyclotomicEval_of_not_intrinsic {n : ℕ}
    (h : ¬ ∃ p : ℕ, intrinsicIndex n p) :
    primitiveValue n = Nat.cyclotomicEval n 2 := by
  rw [primitiveValue, intrinsicFactor, dite_eq_right h, Nat.div_one]

private lemma order_eq_of_primitiveValue_eq {m₁ m₂ q₁ q₂ : ℕ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hq₁ : q₁.Prime) (hq₂ : q₂.Prime)
    (ho₁ : factorOrder q₁ = m₁) (ho₂ : factorOrder q₂ = m₂)
    (hi₁ : ¬ ∃ p : ℕ, intrinsicIndex m₁ p) (hi₂ : ¬ ∃ p : ℕ, intrinsicIndex m₂ p)
    (heq : primitiveValue m₁ = primitiveValue m₂) :
    m₁ = m₂ := by
  rw [primitiveValue_eq_cyclotomicEval_of_not_intrinsic hi₁,
    primitiveValue_eq_cyclotomicEval_of_not_intrinsic hi₂] at heq
  have hz₁ : Nat.IsZsigmondyPrime 2 m₁ q₁ :=
    (Nat.isZsigmondyPrime_iff_orderOf_eq_of_pos (by decide : 1 ≤ (2 : ℕ)) hm₁ hq₁).mpr
      (by simpa only [Nat.cast_ofNat, factorOrder] using ho₁)
  have hz₂ : Nat.IsZsigmondyPrime 2 m₂ q₂ :=
    (Nat.isZsigmondyPrime_iff_orderOf_eq_of_pos (by decide : 1 ≤ (2 : ℕ)) hm₂ hq₂).mpr
      (by simpa only [Nat.cast_ofNat, factorOrder] using ho₂)
  have hd₁ : q₁ ∣ mersenne m₂ :=
    (heq ▸ hz₁.dvd_cyclotomicEval).trans
      (Nat.cyclotomicEval_dvd_pow_sub_one dvd_rfl (by decide : 1 ≤ (2 : ℕ)))
  have hd₂ : q₂ ∣ mersenne m₁ :=
    (heq.symm ▸ hz₂.dvd_cyclotomicEval).trans
      (Nat.cyclotomicEval_dvd_pow_sub_one dvd_rfl (by decide : 1 ≤ (2 : ℕ)))
  exact Nat.dvd_antisymm (ho₁ ▸ factorOrder_dvd.mpr hd₁) (ho₂ ▸ factorOrder_dvd.mpr hd₂)

private lemma card_image_order_lower {S : Finset ℕ} {α X : ℝ}
    (hX : 1 ≤ X)
    (hS : ∀ q ∈ S, q ∈ Finset.Icc 1 ⌊X⌋₊ ∧ q.Prime ∧ Odd q ∧ X ^ α < (factorOrder q : ℝ)) :
    (S.card : ℝ) / X ^ (1 - α) ≤ ((S.image factorOrder).card : ℝ) := by
  have hX_pos : 0 < X := by linarith
  have hpart : (S.card : ℝ) =
      ∑ m ∈ S.image factorOrder, ((S.filter fun q ↦ factorOrder q = m).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_image factorOrder S
  have hfib : ∀ m ∈ S.image factorOrder,
      ((S.filter fun q ↦ factorOrder q = m).card : ℝ) ≤ X ^ (1 - α) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨q₀, hq₀S, rfl⟩
    have ⟨_, hq₀P, hq₀O, hlt⟩ := hS q₀ hq₀S
    have hm_pos : 1 ≤ factorOrder q₀ :=
      Nat.pos_of_dvd_of_pos (factorOrder_dvd_predecessor hq₀P hq₀O) (by have := hq₀P.two_le; omega)
    have hsub : (S.filter fun q ↦ factorOrder q = factorOrder q₀) ⊆
        (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ 2 ≤ q ∧ factorOrder q₀ ∣ q - 1 := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqS, hfeq⟩
      have ⟨hqI, hqP, hqO, _⟩ := hS q hqS
      exact Finset.mem_filter.mpr ⟨hqI, hqP.two_le, hfeq ▸ factorOrder_dvd_predecessor hqP hqO⟩
    calc ((S.filter fun q ↦ factorOrder q = factorOrder q₀).card : ℝ)
        ≤ (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ 2 ≤ q ∧ factorOrder q₀ ∣ q - 1).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ X / (factorOrder q₀ : ℝ) := card_dvd_sub_one_le_real hm_pos (by linarith)
      _ ≤ X / X ^ α :=
          div_le_div_of_nonneg_left (by linarith) (Real.rpow_pos_of_pos hX_pos α) hlt.le
      _ = X ^ (1 - α) := by
          rw [sub_eq_add_neg, Real.rpow_add hX_pos, Real.rpow_one, Real.rpow_neg hX_pos.le, div_eq_mul_inv]
  have hsum : (S.card : ℝ) ≤ ((S.image factorOrder).card : ℝ) * X ^ (1 - α) := by
    rw [hpart]
    exact (Finset.sum_le_sum hfib).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hX_pos (1 - α))).mpr hsum

/-! ### 4. Shared Asymptotic Comparison Helpers -/

private lemma eventually_sixtyOne_bounds {C : ℝ} (hC : 0 < C) :
    ∀ᶠ X : ℝ in atTop,
      Real.exp 20 ≤ X ∧
      2 * (X / ((Real.log X) ^ 2 / 2)) + 2 * X ^ (2 - 2 * ((6103 : ℝ) / 10000)) + 2 ≤
        (C / 2) * X / (Real.log X * Real.log (Real.log X)) ∧
      X ^ ((61 : ℝ) / 100) <
        ((C / 2) * X / (Real.log X * Real.log (Real.log X))) / X ^ (1 - (6103 : ℝ) / 10000) ∧
      (8 : ℝ) * (X + 2) < (2 : ℝ) ^ (⌊(Real.log X) ^ 2⌋₊ / 2) := by
  have hll_log : Tendsto (fun X : ℝ ↦ Real.log (Real.log X) / Real.log X) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    have h2 := h1.comp Real.tendsto_log_atTop
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX
    have hlog : 1 < Real.log X := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hX
    simp [Real.rpow_one]
  have hpow_neg : Tendsto (fun X : ℝ ↦ (Real.log X) ^ 2 / X ^ ((2206 : ℝ) / 10000)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 2206 / 10000)).tendsto_div_nhds_zero
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X _
    simp
  have hgap_pow : Tendsto (fun X : ℝ ↦ (Real.log X) ^ 2 / X ^ ((3 : ℝ) / 10000)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 3 / 10000)).tendsto_div_nhds_zero
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X _
    simp
  filter_upwards [
    eventually_ge_atTop (Real.exp 20),
    hll_log.eventually (eventually_lt_nhds (by positivity : 0 < C / 32)),
    hpow_neg.eventually (eventually_lt_nhds (by positivity : 0 < C / 32)),
    hgap_pow.eventually (eventually_lt_nhds (by positivity : 0 < C / 2))] with
      X hexp20 hll hpow hgap
  have hX_pos : 0 < X := (Real.exp_pos 20).trans_le hexp20
  have hlog20 : 20 ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hexp20
  have hll_pos : 0 < Real.log (Real.log X) := Real.log_pos (by linarith)
  have hll_le : Real.log (Real.log X) ≤ Real.log X := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log X)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨hexp20, ?_, ?_, ?_⟩
  · -- Part 1: error terms ≤ (C / 2) * X / (log X * log (log X))
    have hterm1 : 2 * (X / ((Real.log X) ^ 2 / 2)) ≤
        (C / 8) * X / (Real.log X * Real.log (Real.log X)) := by
      have h1 : 4 * Real.log (Real.log X) ≤ (C / 8) * Real.log X := by
        have := (div_lt_iff₀ (by linarith : 0 < Real.log X)).mp hll
        linarith
      have hlhs : 2 * (X / ((Real.log X) ^ 2 / 2)) = 4 * X / (Real.log X) ^ 2 := by
        have : Real.log X ≠ 0 := by linarith
        field_simp; ring
      rw [hlhs, div_le_div_iff₀ (by positivity) (mul_pos (by linarith) hll_pos)]
      calc 4 * X * (Real.log X * Real.log (Real.log X))
          = (4 * Real.log (Real.log X)) * (X * Real.log X) := by ring
        _ ≤ ((C / 8) * Real.log X) * (X * Real.log X) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (C / 8) * X * (Real.log X) ^ 2 := by ring
    have hterm2 : 2 * X ^ (2 - 2 * ((6103 : ℝ) / 10000)) ≤
        (C / 8) * X / (Real.log X * Real.log (Real.log X)) := by
      have hexp_eq : X = X ^ (2 - 2 * ((6103 : ℝ) / 10000)) * X ^ ((2206 : ℝ) / 10000) := by
        rw [← Real.rpow_add hX_pos]; norm_num
      have h1 : (Real.log X) ^ 2 ≤ (C / 32) * X ^ ((2206 : ℝ) / 10000) := by
        have := (div_lt_iff₀ (Real.rpow_pos_of_pos hX_pos _)).mp hpow
        linarith
      have h2 : Real.log X * Real.log (Real.log X) ≤ (Real.log X) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hll_le (by linarith)
      rw [le_div_iff₀ (mul_pos (by linarith) hll_pos)]
      calc 2 * X ^ (2 - 2 * ((6103 : ℝ) / 10000)) * (Real.log X * Real.log (Real.log X))
          ≤ 2 * X ^ (2 - 2 * ((6103 : ℝ) / 10000)) * ((C / 32) * X ^ ((2206 : ℝ) / 10000)) :=
            mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity)
        _ = (C / 16) * (X ^ (2 - 2 * ((6103 : ℝ) / 10000)) * X ^ ((2206 : ℝ) / 10000)) := by ring
        _ = (C / 16) * X := by rw [← hexp_eq]
        _ ≤ (C / 8) * X := by linarith [mul_pos hC hX_pos]
    have hterm3 : (2 : ℝ) ≤ (C / 4) * X / (Real.log X * Real.log (Real.log X)) := by
      have h1 : (2 : ℝ) ≤ 2 * X ^ (2 - 2 * ((6103 : ℝ) / 10000)) := by
        have : (1 : ℝ) ≤ X ^ (2 - 2 * ((6103 : ℝ) / 10000)) :=
          Real.one_le_rpow (by linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 20)])
            (by norm_num)
        linarith
      have hpos : 0 < (C / 8) * X / (Real.log X * Real.log (Real.log X)) :=
        div_pos (mul_pos (by positivity) hX_pos) (mul_pos (by linarith) hll_pos)
      have hdoub : (C / 4) * X / (Real.log X * Real.log (Real.log X)) =
          2 * ((C / 8) * X / (Real.log X * Real.log (Real.log X))) := by ring
      linarith
    have hsum_rhs : (C / 8) * X / (Real.log X * Real.log (Real.log X)) +
        (C / 8) * X / (Real.log X * Real.log (Real.log X)) +
        (C / 4) * X / (Real.log X * Real.log (Real.log X)) =
        (C / 2) * X / (Real.log X * Real.log (Real.log X)) := by ring
    linarith
  · -- Part 2: X^(61/100) < ((C/2)*X / (log X * log log X)) / X^(1 - 6103/10000)
    have h1 : Real.log X * Real.log (Real.log X) < (C / 2) * X ^ ((3 : ℝ) / 10000) := by
      have hsq : Real.log X * Real.log (Real.log X) ≤ (Real.log X) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hll_le (by linarith)
      have hlt := (div_lt_iff₀ (Real.rpow_pos_of_pos hX_pos _)).mp hgap
      exact hsq.trans_lt hlt
    rw [lt_div_iff₀ (Real.rpow_pos_of_pos hX_pos _), lt_div_iff₀ (mul_pos (by linarith) hll_pos)]
    have hexp : X ^ ((61 : ℝ) / 100) * X ^ (1 - (6103 : ℝ) / 10000) * X ^ ((3 : ℝ) / 10000) = X := by
      rw [← Real.rpow_add hX_pos, ← Real.rpow_add hX_pos]; norm_num
    have hmul := mul_lt_mul_of_pos_left h1
      (mul_pos (Real.rpow_pos_of_pos hX_pos ((61 : ℝ) / 100))
        (Real.rpow_pos_of_pos hX_pos (1 - (6103 : ℝ) / 10000)))
    linarith [show X ^ ((61 : ℝ) / 100) * X ^ (1 - (6103 : ℝ) / 10000) * ((C / 2) * X ^ ((3 : ℝ) / 10000)) =
        (C / 2) * X by rw [show X ^ ((61 : ℝ) / 100) * X ^ (1 - (6103 : ℝ) / 10000) *
          ((C / 2) * X ^ ((3 : ℝ) / 10000)) =
          (C / 2) * (X ^ ((61 : ℝ) / 100) * X ^ (1 - (6103 : ℝ) / 10000) * X ^ ((3 : ℝ) / 10000)) by ring, hexp]]
  · -- Part 3: 8 * (X + 2) < 2 ^ (⌊(log X)^2⌋₊ / 2)
    have hlog2_ge : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.exp_one_lt_d9
      have hexp_half : Real.exp (1 / 2) < 2 := by
        have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num; linarith
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h := Real.log_lt_log (Real.exp_pos _) hexp_half
      rwa [Real.log_exp] at h
    have hb0_ge : (Real.log X) ^ 2 / 4 ≤ ((⌊(Real.log X) ^ 2⌋₊ / 2 : ℕ) : ℝ) := by
      have hfl : (Real.log X) ^ 2 - 1 < (⌊(Real.log X) ^ 2⌋₊ : ℝ) := by
        linarith [Nat.lt_floor_add_one ((Real.log X) ^ 2)]
      have hdiv : (⌊(Real.log X) ^ 2⌋₊ : ℝ) / 2 - 1 ≤ ((⌊(Real.log X) ^ 2⌋₊ / 2 : ℕ) : ℝ) := by
        have hnat : ⌊(Real.log X) ^ 2⌋₊ ≤ 2 * (⌊(Real.log X) ^ 2⌋₊ / 2) + 1 := by omega
        have hcast : (⌊(Real.log X) ^ 2⌋₊ : ℝ) ≤ 2 * ((⌊(Real.log X) ^ 2⌋₊ / 2 : ℕ) : ℝ) + 1 := by
          exact_mod_cast hnat
        linarith
      nlinarith
    have h8_le : 8 * (X + 2) < Real.exp (Real.log X + 3) := by
      have hX_gt2 : 2 < X := by
        have : Real.exp 1 < X := (Real.exp_lt_exp.mpr (by norm_num : (1 : ℝ) < 20)).trans_le hexp20
        linarith [Real.exp_one_gt_two]
      have he3 : (16 : ℝ) < Real.exp 3 := by
        have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 5
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
        norm_num at hs
        linarith
      rw [Real.exp_add, Real.exp_log hX_pos]
      nlinarith
    have hlog_cmp : Real.log X + 3 ≤ ((⌊(Real.log X) ^ 2⌋₊ / 2 : ℕ) : ℝ) * Real.log 2 := by
      have h1 : (Real.log X) ^ 2 / 4 * (1 / 2) ≤ ((⌊(Real.log X) ^ 2⌋₊ / 2 : ℕ) : ℝ) * Real.log 2 :=
        mul_le_mul hb0_ge hlog2_ge.le (by norm_num) (by positivity)
      nlinarith
    calc (8 : ℝ) * (X + 2)
        < Real.exp (Real.log X + 3) := h8_le
      _ ≤ Real.exp (((⌊(Real.log X) ^ 2⌋₊ / 2 : ℕ) : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hlog_cmp
      _ = (2 : ℝ) ^ (⌊(Real.log X) ^ 2⌋₊ / 2) := by
          rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]

/-! ### 5. Class 1 (`b = false`, `m % 8 ≠ 4`, `ω(ψ_m) ≥ 2`) via `(M, u₀) = (8, 7)` -/

private lemma seven_order_dvd_half {q : ℕ} (hq : q.Prime) (h8 : q % 8 = 7) :
    factorOrder q ∣ (q - 1) / 2 := by
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by omega
  have h2ne : (2 : ZMod q) ≠ 0 := by
    have hnd : ¬ q ∣ 2 := fun h ↦ by have := Nat.le_of_dvd (by decide) h; omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 q).mp hnd
  have hsq : IsSquare (2 : ZMod q) := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inr h8)
  have hpow : (2 : ZMod q) ^ (q / 2) = 1 := (ZMod.euler_criterion q h2ne).mp hsq
  have hdvd : factorOrder q ∣ q / 2 := orderOf_dvd_iff_pow_eq_one.mpr hpow
  rwa [show q / 2 = (q - 1) / 2 by omega] at hdvd

theorem primitiveClass_false_sixtyOneHundredths :
    ∀ᶠ X : ℝ in Filter.atTop,
      X ^ ((61 : ℝ) / 100) < ((primitiveClass false X).card : ℝ) := by
  set α : ℝ := 6103 / 10000
  have hM_cap : ∀ q : ℕ, q % 8 = 7 % 8 → ∀ p k : ℕ, p.Prime → p ∣ 8 → p ^ k ∣ q - 1 → p ^ k ≤ 8 := by
    intro q hq p k hp hd hpk
    have hp2 : p = 2 := by
      have hdiv : p ∣ 2 ^ 3 := by simpa using hd
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdiv)
    subst hp2
    have hle : k ≤ 1 := by
      by_contra hgt
      have h4 : 4 ∣ 2 ^ k := by
        have := pow_dvd_pow 2 (show 2 ≤ k by omega); simpa using this
      have := h4.trans hpk
      omega
    exact (Nat.pow_le_pow_right (by decide) hle).trans (by decide)
  obtain ⟨C, hC, hGP⟩ := goldfeldPrimes_lower (M := 8) (u₀ := 7) (α := α)
    (by decide) (by decide) (by decide) hM_cap (by norm_num) sixtyOne03_lt_goldfeld
  filter_upwards [hGP, eventually_sixtyOne_bounds hC] with X hGPX hB
  rcases hB with ⟨hexp20, herr_le, hwin, hpow2_gt⟩
  have hX_pos : 0 < X := (Real.exp_pos 20).trans_le hexp20
  have hX1 : 1 ≤ X := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 20)).trans hexp20
  have hlog20 : 20 ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hexp20
  set b := ⌊(Real.log X) ^ 2⌋₊
  have hb6 : 6 ≤ b := Nat.le_floor (by push_cast; nlinarith)
  have hb_ge : (Real.log X) ^ 2 / 2 ≤ (b : ℝ) := by
    have := Nat.lt_floor_add_one ((Real.log X) ^ 2); nlinarith
  set Q := goldfeldPrimes 8 7 α X
  have hk_dvd : ∀ q ∈ Q, 2 ∣ q - 1 ∧ 0 < (q - 1) / 2 := fun q hq ↦ by
    have hqM := (Finset.mem_filter.mp hq).2.2.1
    omega
  have hk_rough : ∀ q ∈ Q, ∀ l : ℕ, l.Prime → l ∣ (q - 1) / 2 → b < l := by
    intro q hq l hl hld
    have hqM := (Finset.mem_filter.mp hq).2.2.1
    have hqcop := (Finset.mem_filter.mp hq).2.2.2.1
    have hl_odd : l ≠ 2 := by
      intro h2; subst h2
      have : 2 ∣ (q - 1) / 2 := hld
      omega
    have hnd8 : ¬ l ∣ 8 := fun h ↦ by
      have hdiv : l ∣ 2 ^ 3 := by simpa using h
      exact hl_odd ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow hdiv))
    by_contra hle
    have hls : l ∣ siftProd 8 b :=
      Nat.dvd_of_mem_primeFactors (mem_primeFactors_siftProd.mpr ⟨hl, by omega, hnd8⟩)
    exact hl.ne_one (Nat.eq_one_of_dvd_coprimes hqcop (hld.trans (Nat.div_dvd_of_dvd (hk_dvd q hq).1)) hls)
  set B_sq := Q.filter fun q ↦ ¬ Squarefree ((q - 1) / 2)
  set B_ord := Q.filter fun q ↦ ¬ ∃ P : ℕ, P.Prime ∧ P ∣ factorOrder q ∧ X ^ α < (P : ℝ)
  set B_int := Q.filter fun q ↦
      (∃ P : ℕ, P.Prime ∧ P ∣ factorOrder q ∧ X ^ α < (P : ℝ)) ∧
      (∃ p : ℕ, intrinsicIndex (factorOrder q) p)
  set S := Q \ (B_sq ∪ (B_ord ∪ B_int))
  have hBsq : (B_sq.card : ℝ) ≤ X / ((Real.log X) ^ 2 / 2) :=
    (nonSquarefree_count_le hX1 (by omega) hk_dvd hk_rough).trans
      (div_le_div_of_nonneg_left (by linarith) (by positivity) hb_ge)
  have hBord : (B_ord.card : ℝ) ≤ X ^ (2 - 2 * α) :=
    not_dvd_order_count_le (by decide) (by decide) hX1
  have hBint : (B_int.card : ℝ) ≤ X ^ (2 - 2 * α) :=
    intrinsic_count_le (by decide) (by decide) hX1
  have hS_card : (C / 2) * X / (Real.log X * Real.log (Real.log X)) ≤ (S.card : ℝ) := by
    have hsdiff : Q.card ≤ S.card + (B_sq ∪ (B_ord ∪ B_int)).card := by
      have : Q ⊆ S ∪ (B_sq ∪ (B_ord ∪ B_int)) := fun q hq ↦ by
        by_cases h : q ∈ B_sq ∪ (B_ord ∪ B_int)
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq, h⟩)
      exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    have hunion : ((B_sq ∪ (B_ord ∪ B_int)).card : ℝ) ≤ (B_sq.card : ℝ) + (B_ord.card : ℝ) + (B_int.card : ℝ) := by
      have h1 : (B_sq ∪ (B_ord ∪ B_int)).card ≤ B_sq.card + (B_ord ∪ B_int).card := Finset.card_union_le _ _
      have h2 : (B_ord ∪ B_int).card ≤ B_ord.card + B_int.card := Finset.card_union_le _ _
      have h12 : (B_sq ∪ (B_ord ∪ B_int)).card ≤ B_sq.card + B_ord.card + B_int.card := by omega
      exact_mod_cast h12
    have hQ_le : (Q.card : ℝ) ≤ (S.card : ℝ) + ((B_sq ∪ (B_ord ∪ B_int)).card : ℝ) := by exact_mod_cast hsdiff
    have hsplit : (C / 2) * X / (Real.log X * Real.log (Real.log X)) +
        (C / 2) * X / (Real.log X * Real.log (Real.log X)) =
        C * X / (Real.log X * Real.log (Real.log X)) := by ring
    have hnonneg : 0 ≤ X / ((Real.log X) ^ 2 / 2) := by positivity
    dsimp only [α] at hBord hBint
    linarith [hGPX, hQ_le, hunion, hBsq, hBord, hBint, herr_le, hsplit, hnonneg]
  -- Properties of every surviving prime q ∈ S:
  have hS_props : ∀ q ∈ S,
      q ∈ Finset.Icc 1 ⌊X⌋₊ ∧ q.Prime ∧ Odd q ∧ X ^ α < (factorOrder q : ℝ) ∧
      (¬ ∃ p : ℕ, intrinsicIndex (factorOrder q) p) ∧
      primitiveValue (factorOrder q) ∈ primitiveClass false X := by
    intro q hq
    rcases Finset.mem_sdiff.mp hq with ⟨hqG, hnot⟩
    have hnsq : Squarefree ((q - 1) / 2) := by
      by_contra hc; exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqG, hc⟩))
    have hPord : ∃ P : ℕ, P.Prime ∧ P ∣ factorOrder q ∧ X ^ α < (P : ℝ) := by
      by_contra hc
      exact hnot (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqG, hc⟩)))
    have hnint : ¬ ∃ p : ℕ, intrinsicIndex (factorOrder q) p := fun hc ↦
      hnot (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqG, hPord, hc⟩)))
    rcases Finset.mem_filter.mp hqG with ⟨hqI, hqP, hqM, _, _⟩
    have hq8 : q % 8 = 7 := by simpa using hqM
    have hqO : Odd q := Nat.odd_iff.mpr (by omega)
    set m := factorOrder q
    have hm_dvd : m ∣ (q - 1) / 2 := seven_order_dvd_half hqP hq8
    have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd (by omega)
    rcases hPord with ⟨P, hPP, hPdvd, hPlt⟩
    have hm_gt : X ^ α < (m : ℝ) :=
      hPlt.trans_le (Nat.cast_le.mpr (Nat.le_of_dvd hm_pos hPdvd))
    have hm1 : 1 < m := by
      have h1 : (1 : ℝ) ≤ X ^ α := Real.one_le_rpow hX1 (by norm_num)
      exact_mod_cast (h1.trans_lt hm_gt)
    have hm_ltX : (m : ℝ) < X := by
      have h1 : m ≤ (q - 1) / 2 := Nat.le_of_dvd (by omega) hm_dvd
      have h2 : q ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hqI).2
      have h3 : m < ⌊X⌋₊ := by omega
      exact (Nat.cast_lt.mpr h3).trans_le (Nat.floor_le (by linarith))
    have hm_odd : Odd m := (Nat.odd_iff.mpr (by omega : ((q - 1) / 2) % 2 = 1)).of_dvd_nat hm_dvd
    have hm8 : m % 8 ≠ 4 := by obtain ⟨t, ht⟩ := hm_odd; omega
    have hm_sq : Squarefree m := hnsq.squarefree_of_dvd hm_dvd
    have hm_rough : ∀ p : ℕ, p.Prime → p ∣ m → b ≤ p := fun p hp hpd ↦
      (hk_rough q hqG p hp (hpd.trans hm_dvd)).le
    have hcong : (Nat.cyclotomicEval m 2 : ZMod (2 ^ b)) = -1 :=
      cyclotomic_rough_minus hm1 hm_sq hm_rough
    have hz : Nat.IsZsigmondyPrime 2 m q :=
      (Nat.isZsigmondyPrime_iff_orderOf_eq_of_pos (by decide : 1 ≤ (2 : ℕ)) hm_pos hqP).mpr rfl
    have hq_dvd_phi : q ∣ Nat.cyclotomicEval m 2 := hz.dvd_cyclotomicEval
    have hq_lt_2b : q + 1 < 2 ^ b := by
      have hqX : (q : ℝ) ≤ X := (Nat.cast_le.mpr (Finset.mem_Icc.mp hqI).2).trans (Nat.floor_le (by linarith))
      have h2pow : (2 : ℝ) ^ (b / 2) ≤ (2 : ℝ) ^ b :=
        pow_le_pow_right₀ (by norm_num) (Nat.div_le_self b 2)
      have hltR : ((q + 1 : ℕ) : ℝ) < (2 : ℝ) ^ b := by
        push_cast; linarith
      exact_mod_cast hltR
    have hphi_pos : 0 < Nat.cyclotomicEval m 2 :=
      Nat.pos_of_ne_zero (Nat.cyclotomicEval_ne_zero (by decide : 1 < (2 : ℕ)))
    obtain ⟨r, hrP, hrd, hrne⟩ := small_prime_second hphi_pos (by omega : 2 ≤ b) hqP hq_dvd_phi hq_lt_2b hcong
    have hcard2 : 2 ≤ (primitiveValue m).primeFactors.card := by
      rw [primitiveValue_eq_cyclotomicEval_of_not_intrinsic hnint]
      have hpair : ({q, r} : Finset ℕ) ⊆ (Nat.cyclotomicEval m 2).primeFactors := by
        intro t ht
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact Nat.mem_primeFactors.mpr ⟨hqP, hq_dvd_phi, hphi_pos.ne'⟩
        · rw [Finset.mem_singleton.mp ht']
          exact Nat.mem_primeFactors.mpr ⟨hrP, hrd, hphi_pos.ne'⟩
      have h2eq : ({q, r} : Finset ℕ).card = 2 := Finset.card_pair hrne.symm
      calc 2 = ({q, r} : Finset ℕ).card := h2eq.symm
        _ ≤ (Nat.cyclotomicEval m 2).primeFactors.card := Finset.card_le_card hpair
    refine ⟨hqI, hqP, hqO, hm_gt, hnint,
      mem_primitiveClass.mpr ⟨⟨m, hm_pos, hm_ltX, hm8, rfl⟩, hcard2⟩⟩
  set M_set := S.image factorOrder
  have hM_card : (S.card : ℝ) / X ^ (1 - α) ≤ (M_set.card : ℝ) :=
    card_image_order_lower hX1 fun q hq ↦
      let ⟨h1, h2, h3, h4, _, _⟩ := hS_props q hq; ⟨h1, h2, h3, h4⟩
  have hinj_pv : Set.InjOn primitiveValue (M_set : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hm₁) with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hm₂) with ⟨q₂, hq₂, rfl⟩
    have ⟨_, hq₁P, hq₁O, _, hi₁, _⟩ := hS_props q₁ hq₁
    have ⟨_, hq₂P, hq₂O, _, hi₂, _⟩ := hS_props q₂ hq₂
    have hm₁_pos : 0 < factorOrder q₁ :=
      Nat.pos_of_dvd_of_pos (factorOrder_dvd_predecessor hq₁P hq₁O) (by have := hq₁P.two_le; omega)
    have hm₂_pos : 0 < factorOrder q₂ :=
      Nat.pos_of_dvd_of_pos (factorOrder_dvd_predecessor hq₂P hq₂O) (by have := hq₂P.two_le; omega)
    exact order_eq_of_primitiveValue_eq hm₁_pos hm₂_pos hq₁P hq₂P rfl rfl hi₁ hi₂ heq
  have hsub_pc : M_set.image primitiveValue ⊆ primitiveClass false X := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
    rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
    exact (hS_props q hq).2.2.2.2.2
  have hpc_ge : (M_set.card : ℝ) ≤ ((primitiveClass false X).card : ℝ) := by
    rw [← Finset.card_image_of_injOn hinj_pv]
    exact Nat.cast_le.mpr (Finset.card_le_card hsub_pc)
  calc X ^ ((61 : ℝ) / 100)
      < ((C / 2) * X / (Real.log X * Real.log (Real.log X))) / X ^ (1 - α) := hwin
    _ ≤ (S.card : ℝ) / X ^ (1 - α) :=
        div_le_div_of_nonneg_right hS_card (Real.rpow_pos_of_pos hX_pos _).le
    _ ≤ (M_set.card : ℝ) := hM_card
    _ ≤ ((primitiveClass false X).card : ℝ) := hpc_ge

/-! ### 6. Class 2 (`b = true`, `m % 8 = 4`, `ω(ψ_m) ≥ 3`) via `(M, u₀) = (96, 5)` -/

private lemma totient_four_mul_ge {n b : ℕ} {X : ℝ}
    (hnO : Odd n) (hn8 : 8 ≤ n) (hnX : (n : ℝ) ≤ X) (hlog20 : 20 ≤ Real.log X)
    (hb_ge : (Real.log X) ^ 2 / 2 ≤ (b : ℝ))
    (hrough : ∀ p : ℕ, p.Prime → p ∣ n → b < p) :
    n + 4 ≤ (4 * n).totient := by
  have hn_pos : 0 < n := by omega
  have hb_pos : (0 : ℝ) < b := by nlinarith
  have hcop4 : Nat.Coprime 4 n := hnO.coprime_two_left.pow_left 2
  have h4tot : (4 * n).totient = 2 * n.totient := by
    rw [Nat.totient_mul hcop4, show (4 : ℕ).totient = 2 by decide]
  rw [h4tot]
  have hcard_le : (n.primeFactors.card : ℝ) ≤ 2 * Real.log X := by
    have hpow : 2 ^ n.primeFactors.card ≤ n := by
      calc 2 ^ n.primeFactors.card
          = ∏ _p ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ n.primeFactors, p :=
            Finset.prod_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).two_le
        _ ≤ n := Nat.le_of_dvd hn_pos (Nat.prod_primeFactors_dvd n)
    have hpowR : ((2 : ℝ) ^ n.primeFactors.card) ≤ X :=
      (by exact_mod_cast hpow : (2 : ℝ) ^ n.primeFactors.card ≤ (n : ℝ)).trans hnX
    have hlog := Real.log_le_log (by positivity) hpowR
    rw [Real.log_pow] at hlog
    have hlog2_ge : (1 / 2 : ℝ) < Real.log 2 := by
      have hexp_half : Real.exp (1 / 2) < 2 := by
        have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have h := Real.log_lt_log (Real.exp_pos _) hexp_half
      rwa [Real.log_exp] at h
    nlinarith
  have hprod_ge : (1 - (b : ℝ)⁻¹) ^ n.primeFactors.card ≤
      ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hnonneg_prod : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
        (∀ x ∈ s, 0 ≤ f x) → (∀ x ∈ s, f x ≤ g x) → ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
      intro s f g hf hfg
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons]
        have hfa : 0 ≤ f a := hf a (Finset.mem_cons_self a s)
        have hfga : f a ≤ g a := hfg a (Finset.mem_cons_self a s)
        have hps : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg fun x hx ↦ hf x (Finset.mem_cons_of_mem hx)
        have hih := ih (fun x hx ↦ hf x (Finset.mem_cons_of_mem hx)) (fun x hx ↦ hfg x (Finset.mem_cons_of_mem hx))
        exact mul_le_mul hfga hih hps (hfa.trans hfga)
    rw [← Finset.prod_const]
    refine hnonneg_prod _ _ _ (fun _ _ ↦ ?_) fun p hp ↦ ?_
    · have hb1 : (1 : ℝ) ≤ b := by nlinarith
      have : (b : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1
      linarith
    · have hpP := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hbp : (b : ℝ) ≤ p := by exact_mod_cast (hrough p hpP hpd).le
      have hinv : (p : ℝ)⁻¹ ≤ (b : ℝ)⁻¹ := inv_anti₀ hb_pos hbp
      linarith
  have hbern : 1 - (n.primeFactors.card : ℝ) * (b : ℝ)⁻¹ ≤ (1 - (b : ℝ)⁻¹) ^ n.primeFactors.card :=
    one_sub_mul_le_pow_real (inv_le_one_of_one_le₀ (by nlinarith)) n.primeFactors.card
  have hfrac : (n.primeFactors.card : ℝ) * (b : ℝ)⁻¹ ≤ 1 / 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hb_pos]
    nlinarith
  have htotR : (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hq := Nat.totient_eq_mul_prod_factors n
    have hcast := congrArg (Rat.cast (K := ℝ)) hq
    simpa only [Rat.cast_natCast, Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_one,
      Rat.cast_inv] using hcast
  have hgeR : (3 / 4 : ℝ) * (n : ℝ) ≤ (n.totient : ℝ) := by
    rw [htotR]
    have hprod34 : (3 / 4 : ℝ) ≤ ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hprod34 (Nat.cast_nonneg n)
    linarith
  have hfinalR : ((n + 4 : ℕ) : ℝ) ≤ ((2 * n.totient : ℕ) : ℝ) := by
    push_cast
    have hn8R : (8 : ℝ) ≤ n := by exact_mod_cast hn8
    linarith
  exact_mod_cast hfinalR

theorem primitiveClass_true_sixtyOneHundredths :
    ∀ᶠ X : ℝ in Filter.atTop,
      X ^ ((61 : ℝ) / 100) < ((primitiveClass true X).card : ℝ) := by
  set α : ℝ := 6103 / 10000
  have hM_cap : ∀ q : ℕ, q % 96 = 5 % 96 → ∀ p k : ℕ, p.Prime → p ∣ 96 → p ^ k ∣ q - 1 → p ^ k ≤ 96 := by
    intro q hq p k hp hd hpk
    have hp23 : p = 2 ∨ p = 3 := by
      have h2 := hp.two_le; have h96 := Nat.le_of_dvd (by decide) hd
      have hdiv : p ∣ 2 ^ 5 * 3 := by simpa using hd
      rcases hp.dvd_mul.mp hdiv with h2p | h3p
      · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2p)
      · right; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3p
    rcases hp23 with rfl | rfl
    · have hle : k ≤ 2 := by
        by_contra hgt
        have h8 : 8 ∣ 2 ^ k := by
          have := pow_dvd_pow 2 (show 3 ≤ k by omega); simpa using this
        have := h8.trans hpk
        omega
      exact (Nat.pow_le_pow_right (by decide) hle).trans (by decide)
    · have h0 : k = 0 := by
        by_contra hne
        have h3 : 3 ∣ 3 ^ k := dvd_pow_self 3 hne
        have := h3.trans hpk
        omega
      subst h0; decide
  obtain ⟨C, hC, hGP⟩ := goldfeldPrimes_lower (M := 96) (u₀ := 5) (α := α)
    (by decide) (by decide) (by decide) hM_cap (by norm_num) sixtyOne03_lt_goldfeld
  filter_upwards [hGP, eventually_sixtyOne_bounds hC] with X hGPX hB
  rcases hB with ⟨hexp20, herr_le, hwin, hpow2_gt⟩
  have hX_pos : 0 < X := (Real.exp_pos 20).trans_le hexp20
  have hX1 : 1 ≤ X := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 20)).trans hexp20
  have hlog20 : 20 ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hexp20
  set b := ⌊(Real.log X) ^ 2⌋₊
  have hb6 : 6 ≤ b := Nat.le_floor (by push_cast; nlinarith)
  have hb_ge : (Real.log X) ^ 2 / 2 ≤ (b : ℝ) := by
    have := Nat.lt_floor_add_one ((Real.log X) ^ 2); nlinarith
  set b₀ := b / 2
  have hb₀3 : 3 ≤ b₀ := by omega
  set N := ⌊X / (b : ℝ)⌋₊ + 2
  set Q := goldfeldPrimes 96 5 α X
  have hk_dvd : ∀ q ∈ Q, 4 ∣ q - 1 ∧ 0 < (q - 1) / 4 := fun q hq ↦ by
    have hqM := (Finset.mem_filter.mp hq).2.2.1
    have hqP := (Finset.mem_filter.mp hq).2.1
    have : q ≠ 5 → 96 ≤ q := by omega
    -- note q ≥ 5 and q % 96 = 5, wait: if q = 5 then q - 1 = 4, so (q - 1)/4 = 1 > 0!
    omega
  have hk_rough : ∀ q ∈ Q, ∀ l : ℕ, l.Prime → l ∣ (q - 1) / 4 → b < l := by
    intro q hq l hl hld
    have hqM := (Finset.mem_filter.mp hq).2.2.1
    have hqcop := (Finset.mem_filter.mp hq).2.2.2.1
    have hl_ne2 : l ≠ 2 := by
      intro h2; subst h2
      have : 2 ∣ (q - 1) / 4 := hld
      omega
    have hl_ne3 : l ≠ 3 := by
      intro h3; subst h3
      have : 3 ∣ (q - 1) / 4 := hld
      omega
    have hnd96 : ¬ l ∣ 96 := fun h ↦ by
      have hdiv : l ∣ 2 ^ 5 * 3 := by simpa using h
      rcases hl.dvd_mul.mp hdiv with h2l | h3l
      · exact hl_ne2 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp (hl.dvd_of_dvd_pow h2l))
      · exact hl_ne3 ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).mp h3l)
    by_contra hle
    have hls : l ∣ siftProd 96 b :=
      Nat.dvd_of_mem_primeFactors (mem_primeFactors_siftProd.mpr ⟨hl, by omega, hnd96⟩)
    exact hl.ne_one (Nat.eq_one_of_dvd_coprimes hqcop (hld.trans (Nat.div_dvd_of_dvd (hk_dvd q hq).1)) hls)
  set B_sq := Q.filter fun q ↦ ¬ Squarefree ((q - 1) / 4)
  set B_ord := Q.filter fun q ↦ ¬ ∃ P : ℕ, P.Prime ∧ P ∣ factorOrder q ∧ X ^ α < (P : ℝ)
  set B_int := Q.filter fun q ↦
      (∃ P : ℕ, P.Prime ∧ P ∣ factorOrder q ∧ X ^ α < (P : ℝ)) ∧
      (∃ p : ℕ, intrinsicIndex (factorOrder q) p)
  set B_loss := Q.filter fun q ↦ q ∈ fivePowerLoss b₀ N
  set S := Q \ (B_sq ∪ (B_ord ∪ (B_int ∪ B_loss)))
  have hBsq : (B_sq.card : ℝ) ≤ X / ((Real.log X) ^ 2 / 2) :=
    (nonSquarefree_count_le hX1 (by omega) hk_dvd hk_rough).trans
      (div_le_div_of_nonneg_left (by linarith) (by positivity) hb_ge)
  have hBord : (B_ord.card : ℝ) ≤ X ^ (2 - 2 * α) :=
    not_dvd_order_count_le (by decide) (by decide) hX1
  have hBint : (B_int.card : ℝ) ≤ X ^ (2 - 2 * α) :=
    intrinsic_count_le (by decide) (by decide) hX1
  have hBloss : (B_loss.card : ℝ) ≤ X / ((Real.log X) ^ 2 / 2) + 2 := by
    have h1 : B_loss.card ≤ (fivePowerLoss b₀ N).card :=
      Finset.card_le_card fun q hq ↦ (Finset.mem_filter.mp hq).2
    have h2 : (fivePowerLoss b₀ N).card ≤ N := fivePowerLoss_card (by omega) N
    have hNle : (N : ℝ) ≤ X / (b : ℝ) + 2 := by
      dsimp only [N]; push_cast
      linarith [Nat.floor_le (by positivity : 0 ≤ X / (b : ℝ))]
    have hdiv : X / (b : ℝ) ≤ X / ((Real.log X) ^ 2 / 2) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) hb_ge
    have h3 : (B_loss.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1.trans h2
    linarith
  have hS_card : (C / 2) * X / (Real.log X * Real.log (Real.log X)) ≤ (S.card : ℝ) := by
    have hsdiff : Q.card ≤ S.card + (B_sq ∪ (B_ord ∪ (B_int ∪ B_loss))).card := by
      have : Q ⊆ S ∪ (B_sq ∪ (B_ord ∪ (B_int ∪ B_loss))) := fun q hq ↦ by
        by_cases h : q ∈ B_sq ∪ (B_ord ∪ (B_int ∪ B_loss))
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hq, h⟩)
      exact (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    have hunion : ((B_sq ∪ (B_ord ∪ (B_int ∪ B_loss))).card : ℝ) ≤
        (B_sq.card : ℝ) + (B_ord.card : ℝ) + (B_int.card : ℝ) + (B_loss.card : ℝ) := by
      have h1 := Finset.card_union_le B_sq (B_ord ∪ (B_int ∪ B_loss))
      have h2 := Finset.card_union_le B_ord (B_int ∪ B_loss)
      have h3 := Finset.card_union_le B_int B_loss
      have h123 : (B_sq ∪ (B_ord ∪ (B_int ∪ B_loss))).card ≤
          B_sq.card + B_ord.card + B_int.card + B_loss.card := by omega
      exact_mod_cast h123
    have hQ_le : (Q.card : ℝ) ≤ (S.card : ℝ) + ((B_sq ∪ (B_ord ∪ (B_int ∪ B_loss))).card : ℝ) := by
      exact_mod_cast hsdiff
    have hsplit : (C / 2) * X / (Real.log X * Real.log (Real.log X)) +
        (C / 2) * X / (Real.log X * Real.log (Real.log X)) =
        C * X / (Real.log X * Real.log (Real.log X)) := by ring
    dsimp only [α] at hBord hBint
    linarith [hGPX, hQ_le, hunion, hBsq, hBord, hBint, hBloss, herr_le, hsplit]
  -- Properties of every surviving prime q ∈ S:
  have hS_props : ∀ q ∈ S,
      q ∈ Finset.Icc 1 ⌊X⌋₊ ∧ q.Prime ∧ Odd q ∧ X ^ α < (factorOrder q : ℝ) ∧
      (¬ ∃ p : ℕ, intrinsicIndex (factorOrder q) p) ∧
      primitiveValue (factorOrder q) ∈ primitiveClass true X := by
    intro q hq
    rcases Finset.mem_sdiff.mp hq with ⟨hqG, hnot⟩
    have hnsq : Squarefree ((q - 1) / 4) := by
      by_contra hc; exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqG, hc⟩))
    have hPord : ∃ P : ℕ, P.Prime ∧ P ∣ factorOrder q ∧ X ^ α < (P : ℝ) := by
      by_contra hc
      exact hnot (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqG, hc⟩)))
    have hnint : ¬ ∃ p : ℕ, intrinsicIndex (factorOrder q) p := fun hc ↦
      hnot (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqG, hPord, hc⟩))))
    have hnotloss : q ∉ fivePowerLoss b₀ N := fun hc ↦
      hnot (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqG, hc⟩))))
    rcases Finset.mem_filter.mp hqG with ⟨hqI, hqP, hqM, _, _⟩
    have hq96 : q % 96 = 5 := by simpa using hqM
    have hqO : Odd q := Nat.odd_iff.mpr (by omega)
    have hq8 : q ≡ 5 [MOD 8] := by change q % 8 = 5 % 8; omega
    have hq3 : q ≡ 2 [MOD 3] := by change q % 3 = 2 % 3; omega
    obtain ⟨h4n, hn_dvd, hnO, hn_pos, hz⟩ := five_exact_order hqP hq8
    set n := oddQuarterOrder q
    have hq4_eq : q / 4 = (q - 1) / 4 := by omega
    have hn_dvd' : n ∣ (q - 1) / 4 := hq4_eq ▸ hn_dvd
    rcases hPord with ⟨P, hPP, hPdvd, hPlt⟩
    have hm_pos : 0 < factorOrder q := by rw [h4n]; omega
    have hm_gt : X ^ α < (factorOrder q : ℝ) :=
      hPlt.trans_le (Nat.cast_le.mpr (Nat.le_of_dvd hm_pos hPdvd))
    have hXα_big : (100 : ℝ) < X ^ α := by
      have hexp12 : Real.exp 12 ≤ X ^ α := by
        rw [Real.rpow_def_of_pos hX_pos]
        exact Real.exp_le_exp.mpr (by dsimp only [α]; linarith)
      have hs := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 12) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hs
      norm_num at hs
      linarith
    have hn8 : 8 ≤ n := by
      have h4n_gt : (100 : ℝ) < ((4 * n : ℕ) : ℝ) := by
        rw [← h4n]; exact hXα_big.trans hm_gt
      have h4n_nat : 100 < 4 * n := by exact_mod_cast h4n_gt
      omega
    have hn1 : 1 < n := by omega
    have hn_sq : Squarefree n := hnsq.squarefree_of_dvd hn_dvd'
    have hn_rough_b : ∀ p : ℕ, p.Prime → p ∣ n → b < p := fun p hp hpd ↦
      hk_rough q hqG p hp (hpd.trans hn_dvd')
    have hn_auri : auriRough b₀ n := fun p hp hpd ↦ by
      have := hn_rough_b p hp hpd; omega
    have hqX : (q : ℝ) ≤ X :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hqI).2).trans (Nat.floor_le (by linarith))
    have hnX : (n : ℝ) ≤ X := by
      have h1 : n ≤ q / 4 := Nat.le_of_dvd (by omega) hn_dvd
      have h2 : n ≤ q := by omega
      exact (Nat.cast_le.mpr h2).trans hqX
    have ht : n + 4 ≤ (4 * n).totient :=
      totient_four_mul_ge hnO hn8 hnX hlog20 hb_ge hn_rough_b
    have hl : 8 * (n + 2) < 2 ^ b₀ := by
      have hltR : ((8 * (n + 2) : ℕ) : ℝ) < (2 : ℝ) ^ b₀ := by
        push_cast; linarith
      exact_mod_cast hltR
    have hu : q < 2 ^ b₀ := by
      have hltR : (q : ℝ) < (2 : ℝ) ^ b₀ := by linarith
      exact_mod_cast hltR
    have hd : q ∣ Nat.cyclotomicEval (4 * n) 2 := hz.dvd_cyclotomicEval
    have hc : n.Prime → n % 8 ≠ 1 → n + 2 ≤ N := by
      intro _ hne1
      obtain ⟨k, hk⟩ := hn_dvd
      have hk1 : 1 < k := by
        by_contra hle
        have hkeq : k = 1 := by
          have : 0 < k := by
            by_contra h0; push Not at h0; rw [show k = 0 by omega, mul_zero] at hk; omega
          omega
        subst hkeq; rw [mul_one] at hk
        have : (q / 4) % 8 = 1 := by omega
        exact hne1 (hk ▸ this)
      set r := k.minFac
      have hrP : r.Prime := Nat.minFac_prime (by omega)
      have hrd : r ∣ (q - 1) / 4 := (Nat.minFac_dvd k).trans (hq4_eq ▸ ⟨n, by linarith⟩)
      have hrb : b < r := hk_rough q hqG r hrP hrd
      have hrk : r ≤ k := Nat.minFac_le (by omega)
      have hnb : n * b ≤ q := by
        have h1 : n * b ≤ n * k := Nat.mul_le_mul_left n (by omega)
        have h2 : q / 4 ≤ q := Nat.div_le_self q 4
        omega
      have hn_le_div : (n : ℝ) ≤ X / (b : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < b))]
        exact (by exact_mod_cast hnb : (n : ℝ) * (b : ℝ) ≤ (q : ℝ)).trans hqX
      have hn_le_fl : n ≤ ⌊X / (b : ℝ)⌋₊ := Nat.le_floor hn_le_div
      dsimp only [N]; omega
    have hcard3 : 3 ≤ (primitiveValue (factorOrder q)).primeFactors.card := by
      rw [primitiveValue_eq_cyclotomicEval_of_not_intrinsic hnint, h4n]
      exact auri_three_factors hnO hn1 hn_sq ht hn_auri hb₀3 hl hqP hq8 hq3 hd hu hc hnotloss
    have hm_ltX : (factorOrder q : ℝ) < X := by
      have h1 : factorOrder q ≤ q - 1 :=
        Nat.le_of_dvd (by have := hqP.two_le; omega) (factorOrder_dvd_predecessor hqP hqO)
      have h2 : q ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hqI).2
      have h3 : factorOrder q < ⌊X⌋₊ := by omega
      exact (Nat.cast_lt.mpr h3).trans_le (Nat.floor_le (by linarith))
    have hm8 : factorOrder q % 8 = 4 := by
      rw [h4n]; obtain ⟨t, ht⟩ := hnO; omega
    refine ⟨hqI, hqP, hqO, hm_gt, hnint,
      mem_primitiveClass.mpr ⟨⟨factorOrder q, hm_pos, hm_ltX, hm8, rfl⟩, hcard3⟩⟩
  set M_set := S.image factorOrder
  have hM_card : (S.card : ℝ) / X ^ (1 - α) ≤ (M_set.card : ℝ) :=
    card_image_order_lower hX1 fun q hq ↦
      let ⟨h1, h2, h3, h4, _, _⟩ := hS_props q hq; ⟨h1, h2, h3, h4⟩
  have hinj_pv : Set.InjOn primitiveValue (M_set : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hm₁) with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hm₂) with ⟨q₂, hq₂, rfl⟩
    have ⟨_, hq₁P, hq₁O, _, hi₁, _⟩ := hS_props q₁ hq₁
    have ⟨_, hq₂P, hq₂O, _, hi₂, _⟩ := hS_props q₂ hq₂
    have hm₁_pos : 0 < factorOrder q₁ :=
      Nat.pos_of_dvd_of_pos (factorOrder_dvd_predecessor hq₁P hq₁O) (by have := hq₁P.two_le; omega)
    have hm₂_pos : 0 < factorOrder q₂ :=
      Nat.pos_of_dvd_of_pos (factorOrder_dvd_predecessor hq₂P hq₂O) (by have := hq₂P.two_le; omega)
    exact order_eq_of_primitiveValue_eq hm₁_pos hm₂_pos hq₁P hq₂P rfl rfl hi₁ hi₂ heq
  have hsub_pc : M_set.image primitiveValue ⊆ primitiveClass true X := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
    rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
    exact (hS_props q hq).2.2.2.2.2
  have hpc_ge : (M_set.card : ℝ) ≤ ((primitiveClass true X).card : ℝ) := by
    rw [← Finset.card_image_of_injOn hinj_pv]
    exact Nat.cast_le.mpr (Finset.card_le_card hsub_pc)
  calc X ^ ((61 : ℝ) / 100)
      < ((C / 2) * X / (Real.log X * Real.log (Real.log X))) / X ^ (1 - α) := hwin
    _ ≤ (S.card : ℝ) / X ^ (1 - α) :=
        div_le_div_of_nonneg_right hS_card (Real.rpow_pos_of_pos hX_pos _).le
    _ ≤ (M_set.card : ℝ) := hM_card
    _ ≤ ((primitiveClass true X).card : ℝ) := hpc_ge

/-! ### 7. Unified `0.61` Upgrade Theorem & Algebraic Dual Criterion -/

/-- **Unconditional `X ^ (61 / 100)` normalized cyclotomic prime-factor theorem**:
for both classes `b = false` (`m % 8 ≠ 4`, `ω(ψ_m) ≥ 2`) and `b = true`
(`m % 8 = 4`, `ω(ψ_m) ≥ 3`), the number of distinct normalized cyclotomic values
`ψ_m` with `0 < m < X` strictly exceeds `X ^ (61 / 100)` for all sufficiently
large `X`. -/
theorem primitive_classes_count_sixtyOneHundredths :
    ∀ᶠ X : ℝ in Filter.atTop, ∀ b : Bool,
      X ^ ((61 : ℝ) / 100) < ((primitiveClass b X).card : ℝ) := by
  filter_upwards [primitiveClass_false_sixtyOneHundredths,
    primitiveClass_true_sixtyOneHundredths] with X hf ht b
  cases b
  · exact hf
  · exact ht

/-- **Algebraic dual criterion for infinitely many composite Mersenne numbers**:
if the excess of primes `q ≤ x` with prime binary order `factorOrder q` over
`π(⌊log₂(x + 1)⌋₊)` is unbounded, then infinitely many prime-index Mersenne
numbers `2^p - 1` are composite. -/
theorem dual_primeOrder_allPrime_refutation
    (h_unbounded : ∀ B : ℕ, ∃ x : ℕ,
      B < ((Finset.Icc 1 x).filter fun q : ℕ ↦ q.Prime ∧ (factorOrder q).Prime).card -
          ((Finset.Icc 1 (Nat.log 2 (x + 1))).filter Nat.Prime).card) :
    Set.Infinite {p : ℕ | p.Prime ∧ ¬ (mersenne p).Prime} := by
  by_contra hnot
  have hfin : {p : ℕ | p.Prime ∧ ¬ (mersenne p).Prime}.Finite := Set.not_infinite.mp hnot
  set F := hfin.toFinset
  set B := ∑ p ∈ F, (mersenne p).primeFactors.card
  obtain ⟨x, hx⟩ := h_unbounded B
  set S := (Finset.Icc 1 x).filter fun q : ℕ ↦ q.Prime ∧ (factorOrder q).Prime
  set S_prime := S.filter fun q ↦ (mersenne (factorOrder q)).Prime
  set S_comp := S.filter fun q ↦ ¬ (mersenne (factorOrder q)).Prime
  have hS_split : S.card ≤ S_prime.card + S_comp.card := by
    have hsub : S ⊆ S_prime ∪ S_comp := fun q hq ↦ by
      by_cases hp : (mersenne (factorOrder q)).Prime
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hp⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hp⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hSp_le : S_prime.card ≤ ((Finset.Icc 1 (Nat.log 2 (x + 1))).filter Nat.Prime).card := by
    have hq_eq : ∀ q ∈ S_prime, q = mersenne (factorOrder q) := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqS, hmp⟩
      have hqP := (Finset.mem_filter.mp hqS).2.1
      exact (Nat.prime_dvd_prime_iff_eq hqP hmp).mp (factorOrder_dvd.mp dvd_rfl)
    have hinj : Set.InjOn factorOrder (S_prime : Set ℕ) := by
      intro q₁ hq₁ q₂ hq₂ heq
      rw [hq_eq q₁ (Finset.mem_coe.mp hq₁), hq_eq q₂ (Finset.mem_coe.mp hq₂), heq]
    have hsub : S_prime.image factorOrder ⊆
        (Finset.Icc 1 (Nat.log 2 (x + 1))).filter Nat.Prime := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      rcases Finset.mem_filter.mp hq with ⟨hqS, _⟩
      rcases Finset.mem_filter.mp hqS with ⟨hqI, _, hpP⟩
      have hqx : q ≤ x := (Finset.mem_Icc.mp hqI).2
      have hmeq : q = mersenne (factorOrder q) := hq_eq q (Finset.mem_filter.mpr ⟨hqS, (Finset.mem_filter.mp hq).2⟩)
      have hpow : 2 ^ factorOrder q ≤ x + 1 := by
        have h1 : mersenne (factorOrder q) + 1 = 2 ^ factorOrder q := succ_mersenne _
        omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.one_le,
        Nat.le_log_of_pow_le (by decide : 1 < 2) hpow⟩, hpP⟩
    calc S_prime.card
        = (S_prime.image factorOrder).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((Finset.Icc 1 (Nat.log 2 (x + 1))).filter Nat.Prime).card := Finset.card_le_card hsub
  have hSc_le : S_comp.card ≤ B := by
    have hsub : S_comp ⊆ F.biUnion fun p ↦ (mersenne p).primeFactors := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqS, hnotp⟩
      rcases Finset.mem_filter.mp hqS with ⟨_, hqP, hpP⟩
      have hpF : factorOrder q ∈ F := hfin.mem_toFinset.mpr ⟨hpP, hnotp⟩
      have hqmem : q ∈ (mersenne (factorOrder q)).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hqP, factorOrder_dvd.mp dvd_rfl, (mersenne_pos.mpr hpP.pos).ne'⟩
      exact Finset.mem_biUnion.mpr ⟨factorOrder q, hpF, hqmem⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  omega

end MersennePrimes.CyclotomicUpgrade61
