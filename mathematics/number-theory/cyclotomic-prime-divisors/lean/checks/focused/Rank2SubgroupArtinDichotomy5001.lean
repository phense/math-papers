module

public import checks.focused.ChenArtinDichotomy5001
public import checks.focused.FermatPepinTwin
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Rank-2 Subgroup Artin-vs-Two-Base-GCD Dichotomy (`X ^ (5001 / 10000)`) & Cyclic Bit-Rotation

This module proves two unconditional theorems from Round 16B strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero new sieve machinery:

1. **`rank2_artin_or_gcd_two_three_5001` (Two bases alternative):**
   For every sufficiently large `X`, **either**:
   - at least `c * X / (Real.log X) ^ 2` primes `q ≤ X` with `q % 24 = 23` have
     `∃ a ∈ ({2, 3, 6} : Finset ℕ), orderOf (a : ZMod q) = (q - 1) / 2` (so the rank-2
     subgroup `⟨2, 3⟩` equals the entire index-2 quadratic-residue subgroup `(ZMod q)ˣ^2`),
   - **or** at least `c * X ^ (5001 / 10000) / (Real.log X) ^ 2` distinct prime exponents
     `X ^ (5001 / 10000) < p ≤ X` satisfy `1 < Nat.gcd (2 ^ p - 1) (3 ^ p - 1)` (and
     `2 ≤ (mersenne p).primeFactors.card`).
2. **`mersenne_prime_coprime_pow_sub_one` & `mersenne_prime_coprime_diff_pow` (Round 16B Theorem 1A):**
   If `M_p = 2 ^ p - 1` is prime (`p ≥ 3`), then:
   - `Nat.Coprime (2 ^ p - 1) (b ^ p - 1)` for every odd `b` with `3 ≤ b < 2 ^ p - 1`, and
   - `Nat.Coprime (2 ^ p - 1) (r ^ p - s ^ p)` for all odd `r, s` with `1 ≤ s < r < 2 ^ ((p + 1) / 2)`.
-/

public section
noncomputable section

namespace MersennePrimes.Rank2Artin

open Real Finset Filter MersennePrimes MersennePrimes.ChenArtinDichotomy5001
open MersennePrimes.ChenCyclotomicP2 MersennePrimes.Goldfeld
open scoped Classical Polynomial

/-! ### 1. Quadratic-Residue Order of `3` at Primes `q ≡ 23 (mod 24)` -/

private local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- For every prime `q` with `q % 24 = 23`, `3` is a quadratic residue mod `q`, hence
`orderOf (3 : ZMod q) ∣ (q - 1) / 2`. -/
theorem three_order_dvd_half_of_mod24 {q : ℕ} (hq : q.Prime) (hq24 : q % 24 = 23) :
    orderOf (3 : ZMod q) ∣ (q - 1) / 2 := by
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by omega
  have hq3 : q ≠ 3 := by omega
  have hqr := legendreSym.quadratic_reciprocity hq2 (by decide : (3 : ℕ) ≠ 2) hq3
  have hpow : (-1 : ℤ) ^ (q / 2 * (3 / 2)) = -1 := by
    have hodd : Odd (q / 2 * (3 / 2)) := ⟨(q - 3) / 4, by omega⟩
    exact hodd.neg_one_pow
  have hleg3 : legendreSym 3 q = -1 := by
    have h1 : legendreSym 3 q = legendreSym 3 (2 : ℤ) := by
      rw [legendreSym.mod 3 (q : ℤ), legendreSym.mod 3 (2 : ℤ)]
      have hmod : (q : ℤ) % (3 : ℕ) = (2 : ℤ) % (3 : ℕ) := by omega
      rw [hmod]
    rw [h1]; decide
  have hleg : legendreSym q 3 = 1 := by
    rw [hleg3, hpow] at hqr
    push_cast at hqr
    linarith
  have hsq : IsSquare (3 : ZMod q) := by
    have h := (legendreSym.eq_one_iff q (by
      intro h0
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using h0))
      omega)).mp hleg
    simpa using h
  rcases hsq with ⟨x, hx⟩
  have hx_ne : x ≠ 0 := by
    intro h0; subst h0; simp only [mul_zero] at hx
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using hx))
    omega
  have hpow : (3 : ZMod q) ^ ((q - 1) / 2) = 1 := by
    rw [hx, ← sq, ← pow_mul, show 2 * ((q - 1) / 2) = q - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hx_ne
  exact orderOf_dvd_of_pow_eq_one hpow

/-- In any commutative monoid, if `orderOf a` and `orderOf b` are coprime, then
`orderOf (a * b) = orderOf a * orderOf b`. -/
private lemma orderOf_six_of_coprime {q : ℕ}
    (hcop : Nat.Coprime (orderOf (2 : ZMod q)) (orderOf (3 : ZMod q))) :
    orderOf (6 : ZMod q) = orderOf (2 : ZMod q) * orderOf (3 : ZMod q) := by
  have h6 : (6 : ZMod q) = (2 : ZMod q) * (3 : ZMod q) := by norm_num
  rw [h6]
  exact (Commute.all (2 : ZMod q) (3 : ZMod q)).orderOf_mul_eq_mul_orderOf_of_coprime hcop

/-! ### 2. Headline Theorem: Rank-2 Artin-vs-Two-Base-GCD Dichotomy (`X ^ (5001 / 10000)`) -/

/-- **Two bases alternative (`rank2_artin_or_gcd_two_three_5001`):**
Unconditionally (standard Lean axioms only), there exists `c > 0` such that for EVERY
sufficiently large `X`, **either**:
- at least `c * X / (Real.log X) ^ 2` primes `q ≤ X` with `q % 24 = 23` satisfy
  `∃ a ∈ ({2, 3, 6} : Finset ℕ), orderOf (a : ZMod q) = (q - 1) / 2` (so the rank-2
  subgroup `⟨2, 3⟩ ⊆ (ZMod q)ˣ` equals the entire index-2 quadratic-residue subgroup),
- **or** at least `c * X ^ (5001 / 10000) / (Real.log X) ^ 2` distinct prime exponents
  `X ^ (5001 / 10000) < p ≤ X` satisfy `1 < Nat.gcd (2 ^ p - 1) (3 ^ p - 1)` AND
  `2 ≤ (mersenne p).primeFactors.card`. -/
theorem rank2_artin_or_gcd_two_three_5001 :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in Filter.atTop,
      c * X / (Real.log X) ^ 2 ≤
        (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
          q.Prime ∧ q % 24 = 23 ∧
            ∃ a ∈ ({2, 3, 6} : Finset ℕ), orderOf (a : ZMod q) = (q - 1) / 2).card : ℝ) ∨
      c * X ^ (5001 / 10000 : ℝ) / (Real.log X) ^ 2 ≤
        (((Finset.Icc 1 ⌊X⌋₊).filter fun p : ℕ ↦
          p.Prime ∧ X ^ (5001 / 10000 : ℝ) < (p : ℝ) ∧
            1 < Nat.gcd (2 ^ p - 1) (3 ^ p - 1) ∧
            2 ≤ (mersenne p).primeFactors.card).card : ℝ) := by
  obtain ⟨c, hc, hHi⟩ := chen_high_order_mod8_supply
  refine ⟨c / 2, by positivity, ?_⟩
  filter_upwards [hHi, eventually_ge_atTop (Real.exp 64)] with X hG hXexp
  obtain ⟨Qhi, hQcard, hQprop⟩ := hG
  have hX_pos : 0 < X := (Real.exp_pos 64).trans_le hXexp
  have hlogX : 64 ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 64) hXexp
  have hz₀_ge3 : 3 ≤ ⌊X ^ (1 / 8 : ℝ)⌋₊ := by
    have h3le : (3 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]
      have h28 : (16 : ℝ) ≤ Real.exp 4 := by
        have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 4
        rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
      linarith [Real.exp_le_exp.mpr (by linarith : (4 : ℝ) ≤ Real.log X * (1 / 8))]
    exact Nat.le_floor h3le
  -- Every `q ∈ Qhi` automatically has `q % 24 = 23`!
  have hQ_mod24 : ∀ q ∈ Qhi, q % 24 = 23 := by
    intro q hq
    have ⟨_, hqP, hq8, _, _, hrough, _, hgt, _, _⟩ := hQprop q hq
    have hq_gt3 : 3 < q := by
      have h1 : (3 : ℝ) < X ^ (5001 / 10000 : ℝ) := by
        rw [Real.rpow_def_of_pos hX_pos]
        have h24 : (16 : ℝ) ≤ Real.exp 4 := by
          have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 4
          rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
        linarith [Real.exp_le_exp.mpr (by linarith : (4 : ℝ) ≤ Real.log X * (5001 / 10000))]
      have hord_lt : factorOrder q < q := by
        have hdvd := factorOrder_dvd_predecessor hqP (Nat.odd_iff.mpr (by omega))
        have := Nat.le_of_dvd (by omega) hdvd; omega
      have : (3 : ℝ) < (q : ℝ) := lt_trans (lt_trans h1 hgt) (Nat.cast_lt.mpr hord_lt)
      exact_mod_cast this
    have h3_ndvd_q : q % 3 ≠ 0 := fun h ↦ by
      have := ((Nat.dvd_prime hqP).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left (by decide); omega
    have h3_ndvd_half : ((q - 1) / 2) % 3 ≠ 0 := fun h ↦ by
      have := hrough 3 Nat.prime_three (Nat.dvd_of_mod_eq_zero h); omega
    have hq_mod3 : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases hq_mod3 with h3 | h3 <;> omega
  -- Split `Qhi` into `Qgen` (where some `a ∈ {2, 3, 6}` has order `(q - 1) / 2`) and `Qcol` (collision!)
  let isGen : ℕ → Prop := fun q ↦
    ∃ a ∈ ({2, 3, 6} : Finset ℕ), orderOf (a : ZMod q) = (q - 1) / 2
  let Qgen := Qhi.filter isGen
  let Qcol := Qhi.filter (fun q ↦ ¬ isGen q)
  have hpart : (Qhi.card : ℝ) = (Qgen.card : ℝ) + (Qcol.card : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := Qhi) (p := isGen)).symm
  by_cases hbranch : (c / 2) * X / (Real.log X) ^ 2 ≤ (Qgen.card : ℝ)
  · left
    have hsub : Qgen ⊆ (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
        q.Prime ∧ q % 24 = 23 ∧ isGen q := fun q hq ↦ by
      have hqhi := (Finset.mem_filter.mp hq).1
      have ⟨hqI, hqP, _, _, _, _, _, _, _, _⟩ := hQprop q hqhi
      exact Finset.mem_filter.mpr ⟨hqI, hqP, hQ_mod24 q hqhi, (Finset.mem_filter.mp hq).2⟩
    exact hbranch.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))
  · right
    have hQcol_lb : (c / 2) * X / (Real.log X) ^ 2 ≤ (Qcol.card : ℝ) := by
      linarith [show (c / 2) * X / (Real.log X) ^ 2 + (c / 2) * X / (Real.log X) ^ 2 =
        c * X / (Real.log X) ^ 2 by ring]
    -- Project `Qcol` onto `Pcol := Qcol.image factorOrder`
    let Pcol := Qcol.image factorOrder
    have hPcol_lb : (c / 2) * X ^ (5001 / 10000 : ℝ) / (Real.log X) ^ 2 ≤ (Pcol.card : ℝ) := by
      have hpartP : (Qcol.card : ℝ) = ∑ p ∈ Pcol, ((Qcol.filter fun q ↦ factorOrder q = p).card : ℝ) := by
        exact_mod_cast Finset.card_eq_sum_card_image factorOrder Qcol
      have hfib : ∀ p ∈ Pcol, ((Qcol.filter fun q ↦ factorOrder q = p).card : ℝ) ≤ X ^ (4999 / 10000 : ℝ) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨q₀, hq₀, rfl⟩
        have ⟨_, hq₀P, hq₀8, _, _, _, hdvd₀, hgt₀, _, _⟩ := hQprop q₀ (Finset.mem_filter.mp hq₀).1
        have hm_pos : 1 ≤ factorOrder q₀ := Nat.pos_of_dvd_of_pos hdvd₀ (by omega)
        have hsub : Qcol.filter (fun q ↦ factorOrder q = factorOrder q₀) ⊆
            (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦ 2 ≤ q ∧ factorOrder q₀ ∣ q - 1 := fun q hq ↦ by
          have ⟨hqI, hqP, hq8, _, _, _, _, _, _, _⟩ := hQprop q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
          have hfeq := (Finset.mem_filter.mp hq).2
          exact Finset.mem_filter.mpr ⟨hqI, hqP.two_le, hfeq ▸ factorOrder_dvd_predecessor hqP (Nat.odd_iff.mpr (by omega))⟩
        calc ((Qcol.filter fun q ↦ factorOrder q = factorOrder q₀).card : ℝ)
            ≤ ((⌊X⌋₊ / factorOrder q₀ : ℕ) : ℝ) :=
              Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (card_dvd_sub_one_le hm_pos ⌊X⌋₊))
          _ ≤ X / (factorOrder q₀ : ℝ) :=
              Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hX_pos.le) (by positivity))
          _ ≤ X / X ^ (5001 / 10000 : ℝ) := div_le_div_of_nonneg_left hX_pos.le (by positivity) hgt₀.le
          _ = X ^ (4999 / 10000 : ℝ) := by rw [div_eq_iff (by positivity), ← Real.rpow_add hX_pos]; norm_num
      have hsum : (Qcol.card : ℝ) ≤ (Pcol.card : ℝ) * X ^ (4999 / 10000 : ℝ) := by
        rw [hpartP]; exact (Finset.sum_le_sum hfib).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      have hdiv : (Qcol.card : ℝ) / X ^ (4999 / 10000 : ℝ) ≤ (Pcol.card : ℝ) :=
        (div_le_iff₀ (by positivity)).mpr hsum
      have hpow_eq : ((c / 2) * X / (Real.log X) ^ 2) / X ^ (4999 / 10000 : ℝ) =
          (c / 2) * X ^ (5001 / 10000 : ℝ) / (Real.log X) ^ 2 := by
        have hXsplit : X = X ^ (5001 / 10000 : ℝ) * X ^ (4999 / 10000 : ℝ) := by
          rw [← Real.rpow_add hX_pos]; norm_num
        have hlog_ne : (Real.log X) ^ 2 ≠ 0 := by positivity
        have h4999_ne : X ^ (4999 / 10000 : ℝ) ≠ 0 := by positivity
        field_simp [hlog_ne, h4999_ne]
        rw [mul_comm, ← hXsplit]
      exact hpow_eq ▸ (div_le_div_of_nonneg_right hQcol_lb (by positivity)).trans hdiv
    -- Show EVERY `p ∈ Pcol` is prime, `> X^(5001/10000)`, has `1 < gcd(2^p - 1, 3^p - 1)` AND `2 ≤ ω(M_p)`!
    have hsub_P : Pcol ⊆ (Finset.Icc 1 ⌊X⌋₊).filter fun p : ℕ ↦
        p.Prime ∧ X ^ (5001 / 10000 : ℝ) < (p : ℝ) ∧
          1 < Nat.gcd (2 ^ p - 1) (3 ^ p - 1) ∧
          2 ≤ (mersenne p).primeFactors.card := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      rcases Finset.mem_filter.mp hq with ⟨hqhi, hnotGen⟩
      have ⟨hqI, hqP, hq8, hsq, hcard2, _, hdvd2, hgt, _, h2fac⟩ := hQprop q hqhi
      have hq24 : q % 24 = 23 := hQ_mod24 q hqhi
      have hord2_eq : factorOrder q = orderOf (2 : ZMod q) := rfl
      have hord2_ne_half : factorOrder q ≠ (q - 1) / 2 := fun heq ↦
        hnotGen ⟨2, by simp, hord2_eq ▸ heq⟩
      have hord3_ne_half : orderOf (3 : ZMod q) ≠ (q - 1) / 2 := fun heq ↦
        hnotGen ⟨3, by simp, heq⟩
      have hord6_ne_half : orderOf (6 : ZMod q) ≠ (q - 1) / 2 := fun heq ↦
        hnotGen ⟨6, by simp, heq⟩
      have hord2_pos : 0 < factorOrder q := Nat.pos_of_dvd_of_pos hdvd2 (by omega)
      have hord2_gt1 : 1 < factorOrder q := by
        have h1 : (1 : ℝ) < X ^ (5001 / 10000 : ℝ) := by
          rw [Real.rpow_def_of_pos hX_pos]
          have : (0 : ℝ) < Real.log X * (5001 / 10000) := by linarith
          simpa [Real.exp_zero] using Real.exp_lt_exp.mpr this
        exact_mod_cast lt_trans h1 hgt
      -- Since `factorOrder q ∣ (q - 1) / 2`, `factorOrder q ≠ (q - 1) / 2`, `(q-1)/2` is squarefree with `≤ 2` prime factors,
      -- `(q - 1) / 2 = p₁ * p₂` with `p₁ = factorOrder q` and `p₂` distinct primes!
      obtain ⟨p₂, hfac⟩ := hdvd2
      have hp₂_gt1 : 1 < p₂ := by
        by_contra h; have : p₂ = 0 ∨ p₂ = 1 := by omega
        rcases this with rfl | rfl <;> simp at hfac <;> omega
      have hcop12 : Nat.Coprime (factorOrder q) p₂ :=
        Nat.coprime_of_squarefree_mul (hfac ▸ hsq)
      have hp₁_prime : (factorOrder q).Prime := by
        have hpf1 : 1 ≤ (factorOrder q).primeFactors.card :=
          Finset.card_pos.mpr ⟨Nat.minFac (factorOrder q),
            Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hord2_gt1.ne', Nat.minFac_dvd _, hord2_pos.ne'⟩⟩
        have hpf2 : 1 ≤ p₂.primeFactors.card :=
          Finset.card_pos.mpr ⟨Nat.minFac p₂,
            Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hp₂_gt1.ne', Nat.minFac_dvd _, by omega⟩⟩
        have hdisj : Disjoint (factorOrder q).primeFactors p₂.primeFactors :=
          Nat.Coprime.disjoint_primeFactors hcop12
        have hsum_pf : (factorOrder q).primeFactors.card + p₂.primeFactors.card ≤ 2 := by
          rw [← Finset.card_union_of_disjoint hdisj, ← Nat.primeFactors_mul hord2_pos.ne' (by omega), ← hfac]
          exact hcard2
        have hcard1 : (factorOrder q).primeFactors.card = 1 := by omega
        obtain ⟨r0, hr0⟩ := Finset.card_eq_one.mp hcard1
        have hr0P := Nat.prime_of_mem_primeFactors (hr0 ▸ Finset.mem_singleton_self r0)
        have hsq1 : Squarefree (factorOrder q) := hsq.squarefree_of_dvd (hfac ▸ dvd_mul_right _ _)
        have heq_r0 : factorOrder q = r0 := by
          have := Nat.prod_primeFactors_of_squarefree hsq1
          rw [hr0, Finset.prod_singleton] at this; exact this.symm
        exact heq_r0 ▸ hr0P
      have hp₂_prime : p₂.Prime := by
        have hpf1 : (factorOrder q).primeFactors.card = 1 := by rw [hp₁_prime.primeFactors, Finset.card_singleton]
        have hpf2 : 1 ≤ p₂.primeFactors.card :=
          Finset.card_pos.mpr ⟨Nat.minFac p₂,
            Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hp₂_gt1.ne', Nat.minFac_dvd _, by omega⟩⟩
        have hdisj : Disjoint (factorOrder q).primeFactors p₂.primeFactors :=
          Nat.Coprime.disjoint_primeFactors hcop12
        have hsum_pf : (factorOrder q).primeFactors.card + p₂.primeFactors.card ≤ 2 := by
          rw [← Finset.card_union_of_disjoint hdisj, ← Nat.primeFactors_mul hord2_pos.ne' (by omega), ← hfac]
          exact hcard2
        have hcard1 : p₂.primeFactors.card = 1 := by omega
        obtain ⟨r0, hr0⟩ := Finset.card_eq_one.mp hcard1
        have hr0P := Nat.prime_of_mem_primeFactors (hr0 ▸ Finset.mem_singleton_self r0)
        have hsq2 : Squarefree p₂ := hsq.squarefree_of_dvd (hfac ▸ dvd_mul_left _ _)
        have heq_r0 : p₂ = r0 := by
          have := Nat.prod_primeFactors_of_squarefree hsq2
          rw [hr0, Finset.prod_singleton] at this; exact this.symm
        exact heq_r0 ▸ hr0P
      -- Now `orderOf (3 : ZMod q) ∣ (q - 1) / 2 = factorOrder q * p₂` and `orderOf (3 : ZMod q) ∉ {1, (q-1)/2, p₂}`!
      have hdvd3 : orderOf (3 : ZMod q) ∣ factorOrder q * p₂ :=
        hfac ▸ three_order_dvd_half_of_mod24 hqP hq24
      have hord3_ne1 : orderOf (3 : ZMod q) ≠ 1 := by
        intro h1
        have h3eq1 : (3 : ZMod q) = 1 := by simpa [h1] using pow_orderOf_eq_one (3 : ZMod q)
        have h20 : ((2 : ℕ) : ZMod q) = 0 := by
          have : (2 : ZMod q) = 0 := by linear_combination h3eq1
          simpa using this
        have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 q).mp h20)
        omega
      have hord3_ne_p2 : orderOf (3 : ZMod q) ≠ p₂ := by
        intro heq
        have h6 := orderOf_six_of_coprime (by rw [← hord2_eq, heq]; exact hcop12)
        rw [← hord2_eq, heq, ← hfac] at h6
        exact hord6_ne_half h6
      -- The only divisors of `p₁ * p₂` (distinct primes) are `1, p₁, p₂, p₁ * p₂` → forces `orderOf (3 : ZMod q) = factorOrder q`!
      have hord3_eq : orderOf (3 : ZMod q) = factorOrder q := by
        have hd1 := Nat.dvd_mul.mp hdvd3
        rcases hd1 with ⟨a, b, ha, hb, hab⟩
        rcases (Nat.dvd_prime hp₁_prime).mp ha with rfl | rfl
        · rcases (Nat.dvd_prime hp₂_prime).mp hb with rfl | rfl
          · simp at hab; exact absurd hab.symm hord3_ne1
          · simp at hab; exact absurd hab.symm hord3_ne_p2
        · rcases (Nat.dvd_prime hp₂_prime).mp hb with rfl | rfl
          · simpa using hab.symm
          · rw [← hfac] at hab; exact absurd hab.symm hord3_ne_half
      -- Hence `q ∣ 2 ^ (factorOrder q) - 1` AND `q ∣ 3 ^ (factorOrder q) - 1`, so `1 < q ≤ gcd`!
      have hq_dvd2 : q ∣ 2 ^ (factorOrder q) - 1 := by
        have hpow : (2 : ZMod q) ^ (factorOrder q) = 1 := pow_orderOf_eq_one (2 : ZMod q)
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ 2 (by omega)),
          Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow, sub_self]
      have hq_dvd3 : q ∣ 3 ^ (factorOrder q) - 1 := by
        have hpow : (3 : ZMod q) ^ (factorOrder q) = 1 := by
          rw [← hord3_eq]; exact pow_orderOf_eq_one (3 : ZMod q)
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ 3 (by omega)),
          Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow, sub_self]
      have hq_dvd_gcd : q ∣ Nat.gcd (2 ^ (factorOrder q) - 1) (3 ^ (factorOrder q) - 1) :=
        Nat.dvd_gcd hq_dvd2 hq_dvd3
      have hgcd_pos : 0 < Nat.gcd (2 ^ (factorOrder q) - 1) (3 ^ (factorOrder q) - 1) :=
        Nat.gcd_pos_of_pos_left _ (by
          have : 2 ≤ 2 ^ (factorOrder q) := le_self_pow₀ (by omega) hord2_pos.ne'
          omega)
      have hgcd_gt1 : 1 < Nat.gcd (2 ^ (factorOrder q) - 1) (3 ^ (factorOrder q) - 1) :=
        lt_of_lt_of_le hqP.one_lt (Nat.le_of_dvd hgcd_pos hq_dvd_gcd)
      -- Also `Nat.cyclotomicEval p 2 = mersenne p` for prime `p`
      have hcyc_eq : Nat.cyclotomicEval (factorOrder q) 2 = mersenne (factorOrder q) := by
        have hprod := Nat.prod_cyclotomicEval_eq_pow_sub_one hord2_pos (by omega : 1 ≤ 2)
        rw [hp₁_prime.divisors, Finset.prod_pair (Ne.symm hp₁_prime.ne_one),
          Nat.cyclotomicEval_one (by omega : 1 ≤ 2)] at hprod
        simpa [mersenne] using hprod
      have hle_X : factorOrder q ≤ ⌊X⌋₊ :=
        (Nat.le_of_dvd (by omega) (hfac ▸ dvd_mul_right _ _)).trans
          ((by omega : (q - 1) / 2 ≤ q).trans (Finset.mem_Icc.mp hqI).2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hord2_pos, hle_X⟩,
        hp₁_prime, hgt, hgcd_gt1, hcyc_eq ▸ h2fac⟩
    exact hPcol_lb.trans (Nat.cast_le.mpr (Finset.card_le_card hsub_P))

/-! ### 3. Round 16B Theorem 1A: Zero-QR Cyclic Bit-Rotation Rigidity for Prime `M_p` -/

/-- Exact characterization of `p`-th roots of unity in `ZMod (2^p - 1)` when `2^p - 1` is prime:
every root of `X^p = 1` in `ZMod (2^p - 1)` is a power of `2` (`2^k` for some `k < p`). -/
theorem pow_p_eq_one_iff_pow_two {p : ℕ} (hp : p.Prime) (hMp : (2 ^ p - 1).Prime)
    (x : ZMod (2 ^ p - 1)) :
    x ^ p = 1 ↔ ∃ k < p, x = (2 : ZMod (2 ^ p - 1)) ^ k := by
  have : Fact (2 ^ p - 1).Prime := ⟨hMp⟩
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_pow p 2 (by omega)
  have h2p : (2 : ZMod (2 ^ p - 1)) ^ p = 1 := by
    have h0 : ((2 ^ p - 1 : ℕ) : ZMod (2 ^ p - 1)) = 0 := ZMod.natCast_self _
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  constructor
  · intro hxp
    -- The `p` powers `2^k` (`k < p`) are pairwise distinct roots of `P = X^p - 1` of degree `p`!
    let P : (ZMod (2 ^ p - 1))[X] := Polynomial.X ^ p - Polynomial.C 1
    have hP_deg : P.natDegree = p := Polynomial.natDegree_X_pow_sub_C 1
    have hP_ne : P ≠ 0 := by
      intro h0
      have hdeg := congr_arg Polynomial.natDegree h0
      rw [hP_deg, Polynomial.natDegree_zero] at hdeg
      exact hp.ne_zero hdeg
    let S : Finset (ZMod (2 ^ p - 1)) := (Finset.range p).image (fun k ↦ (2 : ZMod (2 ^ p - 1)) ^ k)
    have hp1_ne : p - 1 ≠ 0 := by have := hp.two_le; omega
    have hinj : Set.InjOn (fun k : ℕ ↦ (2 : ZMod (2 ^ p - 1)) ^ k) (Finset.range p : Set ℕ) := by
      intro a ha b hb hab
      have halt : a < p := Finset.mem_range.mp (Finset.mem_coe.mp ha)
      have hblt : b < p := Finset.mem_range.mp (Finset.mem_coe.mp hb)
      have h2a_lt : 2 ^ a < 2 ^ p - 1 := by
        have hle : 2 ^ a ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hmul : 2 * 2 ^ (p - 1) = 2 ^ p := by
          rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
        have hpos : 2 ≤ 2 ^ (p - 1) := le_self_pow₀ (by omega) hp1_ne
        omega
      have h2b_lt : 2 ^ b < 2 ^ p - 1 := by
        have hle : 2 ^ b ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hmul : 2 * 2 ^ (p - 1) = 2 ^ p := by
          rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
        have hpos : 2 ≤ 2 ^ (p - 1) := le_self_pow₀ (by omega) hp1_ne
        omega
      have hcast : ((2 ^ a : ℕ) : ZMod (2 ^ p - 1)) = ((2 ^ b : ℕ) : ZMod (2 ^ p - 1)) := by
        simpa using hab
      have hval := congr_arg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt h2a_lt, ZMod.val_natCast_of_lt h2b_lt] at hval
      exact Nat.pow_right_injective (by omega : 2 ≤ 2) hval
    have hS_card : S.card = p := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hS_roots : ∀ y ∈ S, y ∈ P.roots := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      rw [← pow_mul, mul_comm k p, pow_mul, h2p, one_pow, sub_self]
    by_contra hx_nmem
    have hx_nS : x ∉ S := fun hxS ↦ by
      rcases Finset.mem_image.mp hxS with ⟨k, hk, rfl⟩
      exact hx_nmem ⟨k, Finset.mem_range.mp hk, rfl⟩
    have hx_root : x ∈ P.roots := by
      rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, hxp, sub_self]
    have hsub : (insert x S).val ⊆ P.roots := by
      intro y hy
      rw [Finset.mem_val, Finset.mem_insert] at hy
      rcases hy with rfl | hyS
      · exact hx_root
      · exact hS_roots y hyS
    have hcard_le : p + 1 ≤ P.roots.card := by
      have h1' : (insert x S).val.card = p + 1 := by
        change (insert x S).card = p + 1
        rw [Finset.card_insert_of_notMem hx_nS, hS_card]
      have h2' : (insert x S).val.card ≤ P.roots.card :=
        Multiset.card_le_card ((Multiset.le_iff_subset (insert x S).nodup).mpr hsub)
      omega
    have hroots_le : P.roots.card ≤ p := (Polynomial.card_roots' P).trans hP_deg.le
    omega
  · rintro ⟨k, _, rfl⟩
    rw [← pow_mul, mul_comm k p, pow_mul, h2p, one_pow]

/-- **Round 16B Theorem 1A (Part 1):**
If `2 ^ p - 1` is prime (`p` prime), then for every odd `b` with `3 ≤ b < 2 ^ p - 1`,
`Nat.Coprime (2 ^ p - 1) (b ^ p - 1)`. -/
theorem mersenne_prime_coprime_pow_sub_one {p b : ℕ} (hp : p.Prime) (hMp : (2 ^ p - 1).Prime)
    (hb_odd : Odd b) (hb3 : 3 ≤ b) (hblt : b < 2 ^ p - 1) :
    Nat.Coprime (2 ^ p - 1) (b ^ p - 1) := by
  refine hMp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
  have h1 : 1 ≤ b ^ p := Nat.one_le_pow p b (by omega)
  have hbp : (b : ZMod (2 ^ p - 1)) ^ p = 1 := by
    have h0 : ((b ^ p - 1 : ℕ) : ZMod (2 ^ p - 1)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  obtain ⟨k, hkp, hk⟩ := (pow_p_eq_one_iff_pow_two hp hMp (b : ZMod (2 ^ p - 1))).mp hbp
  have h2k_lt : 2 ^ k < 2 ^ p - 1 := by
    have hp1_ne : p - 1 ≠ 0 := by have := hp.two_le; omega
    have hle : 2 ^ k ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmul : 2 * 2 ^ (p - 1) = 2 ^ p := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hp.one_lt.le]
    have hpos : 2 ≤ 2 ^ (p - 1) := le_self_pow₀ (by omega) hp1_ne
    omega
  have hcast : (b : ZMod (2 ^ p - 1)) = ((2 ^ k : ℕ) : ZMod (2 ^ p - 1)) := by simpa using hk
  have hval := congr_arg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt hblt, ZMod.val_natCast_of_lt h2k_lt] at hval
  rcases k with _ | k'
  · simp at hval; omega
  · have heven : Even b := by
      rw [hval, pow_succ']; exact ⟨2 ^ k', by ring⟩
    exact (Nat.not_even_iff_odd.mpr hb_odd) heven

/-- **Round 16B Theorem 1A (Part 2 — Cyclic Bit-Rotation Rigidity):**
If `2 ^ p - 1` is prime (`p ≥ 3` prime), then for all odd `r, s` with
`1 ≤ s < r < 2 ^ ((p + 1) / 2)`, `Nat.Coprime (2 ^ p - 1) (r ^ p - s ^ p)`. -/
theorem mersenne_prime_coprime_diff_pow {p r s : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (hMp : (2 ^ p - 1).Prime) (hr_odd : Odd r) (hs_odd : Odd s)
    (hs1 : 1 ≤ s) (hsr : s < r) (hr_lt : r < 2 ^ ((p + 1) / 2)) :
    Nat.Coprime (2 ^ p - 1) (r ^ p - s ^ p) := by
  have : Fact (2 ^ p - 1).Prime := ⟨hMp⟩
  have hp_odd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left (by omega)
  have hhalf_add : (p - 1) / 2 + (p + 1) / 2 = p := by omega
  have h2half_lt : 2 ^ ((p + 1) / 2) ≤ 2 ^ p - 1 := by
    have h1 : (p + 1) / 2 ≤ p - 1 := by omega
    have h2 : 2 ^ ((p + 1) / 2) ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by omega) h1
    have hmul : 2 * 2 ^ (p - 1) = 2 ^ p := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    have hpos : 2 ≤ 2 ^ (p - 1) := le_self_pow₀ (by omega) (by omega)
    omega
  refine hMp.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
  have hsle : s ^ p ≤ r ^ p := Nat.pow_le_pow_left hsr.le p
  have hr_eq_sp : (r : ZMod (2 ^ p - 1)) ^ p = (s : ZMod (2 ^ p - 1)) ^ p := by
    have h0 : ((r ^ p - s ^ p : ℕ) : ZMod (2 ^ p - 1)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [Nat.cast_sub hsle, Nat.cast_pow, Nat.cast_pow] at h0
    exact sub_eq_zero.mp h0
  have hs_ne : (s : ZMod (2 ^ p - 1)) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff s (2 ^ p - 1)).mp h0)
    omega
  have hdiv_p : ((r : ZMod (2 ^ p - 1)) * (s : ZMod (2 ^ p - 1))⁻¹) ^ p = 1 := by
    rw [mul_pow, inv_pow, hr_eq_sp, mul_inv_cancel₀ (pow_ne_zero p hs_ne)]
  obtain ⟨k, hkp, hk⟩ := (pow_p_eq_one_iff_pow_two hp hMp _).mp hdiv_p
  have hr_mod : (r : ZMod (2 ^ p - 1)) = (2 : ZMod (2 ^ p - 1)) ^ k * (s : ZMod (2 ^ p - 1)) := by
    calc (r : ZMod (2 ^ p - 1))
        = ((r : ZMod (2 ^ p - 1)) * (s : ZMod (2 ^ p - 1))⁻¹) * (s : ZMod (2 ^ p - 1)) := by
          rw [mul_assoc, inv_mul_cancel₀ hs_ne, mul_one]
      _ = (2 : ZMod (2 ^ p - 1)) ^ k * (s : ZMod (2 ^ p - 1)) := by rw [hk]
  by_cases hk0 : k = 0
  · subst hk0
    simp only [pow_zero, one_mul] at hr_mod
    have hval := congr_arg ZMod.val hr_mod
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    omega
  · by_cases hkhalf : k ≤ (p - 1) / 2
    · -- `2^k * s < 2^p - 1`, so `r = 2^k * s`, contradicting `Odd r`!
      have hprod_lt : 2 ^ k * s < 2 ^ p - 1 := by
        have h1 : 2 ^ k ≤ 2 ^ ((p - 1) / 2) := Nat.pow_le_pow_right (by omega) hkhalf
        have h2 : s ≤ 2 ^ ((p + 1) / 2) - 1 := by omega
        have h3 : 2 ^ k * s ≤ 2 ^ ((p - 1) / 2) * (2 ^ ((p + 1) / 2) - 1) := Nat.mul_le_mul h1 h2
        have h4 : 2 ^ ((p - 1) / 2) * 2 ^ ((p + 1) / 2) = 2 ^ p := by rw [← pow_add, hhalf_add]
        have h5 : 2 ≤ 2 ^ ((p - 1) / 2) := le_self_pow₀ (by omega) (by omega)
        have h6 : 2 ^ ((p - 1) / 2) * (2 ^ ((p + 1) / 2) - 1) = 2 ^ p - 2 ^ ((p - 1) / 2) := by
          rw [Nat.mul_sub_left_distrib, h4, mul_one]
        omega
      have hcast : (r : ZMod (2 ^ p - 1)) = ((2 ^ k * s : ℕ) : ZMod (2 ^ p - 1)) := by
        simpa [Nat.cast_mul, Nat.cast_pow] using hr_mod
      have hval := congr_arg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hprod_lt] at hval
      have heven : Even r := by
        rw [hval]
        rcases k with _ | k'
        · omega
        · rw [pow_succ']; exact ⟨2 ^ k' * s, by ring⟩
      exact (Nat.not_even_iff_odd.mpr hr_odd) heven
    · -- `(p + 1)/2 ≤ k < p`, so `1 ≤ p - k ≤ (p - 1)/2`, multiply by `2^(p - k)` → `s = 2^(p - k) * r`, contradicting `Odd s`!
      set j := p - k
      have hj_pos : 1 ≤ j := by omega
      have hj_le : j ≤ (p - 1) / 2 := by omega
      have h2p : (2 : ZMod (2 ^ p - 1)) ^ p = 1 := by
        have h0 : ((2 ^ p - 1 : ℕ) : ZMod (2 ^ p - 1)) = 0 := ZMod.natCast_self _
        rw [Nat.cast_sub (Nat.one_le_pow p 2 (by omega)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
        exact sub_eq_zero.mp h0
      have hs_mod : (s : ZMod (2 ^ p - 1)) = (2 : ZMod (2 ^ p - 1)) ^ j * (r : ZMod (2 ^ p - 1)) := by
        calc (s : ZMod (2 ^ p - 1))
            = (2 : ZMod (2 ^ p - 1)) ^ p * (s : ZMod (2 ^ p - 1)) := by rw [h2p, one_mul]
          _ = (2 : ZMod (2 ^ p - 1)) ^ j * ((2 : ZMod (2 ^ p - 1)) ^ k * (s : ZMod (2 ^ p - 1))) := by
              rw [← mul_assoc, ← pow_add, show j + k = p by omega]
          _ = (2 : ZMod (2 ^ p - 1)) ^ j * (r : ZMod (2 ^ p - 1)) := by rw [← hr_mod]
      have hprod_lt : 2 ^ j * r < 2 ^ p - 1 := by
        have h1 : 2 ^ j ≤ 2 ^ ((p - 1) / 2) := Nat.pow_le_pow_right (by omega) hj_le
        have h2 : r ≤ 2 ^ ((p + 1) / 2) - 1 := by omega
        have h3 : 2 ^ j * r ≤ 2 ^ ((p - 1) / 2) * (2 ^ ((p + 1) / 2) - 1) := Nat.mul_le_mul h1 h2
        have h4 : 2 ^ ((p - 1) / 2) * 2 ^ ((p + 1) / 2) = 2 ^ p := by rw [← pow_add, hhalf_add]
        have h5 : 2 ≤ 2 ^ ((p - 1) / 2) := le_self_pow₀ (by omega) (by omega)
        have h6 : 2 ^ ((p - 1) / 2) * (2 ^ ((p + 1) / 2) - 1) = 2 ^ p - 2 ^ ((p - 1) / 2) := by
          rw [Nat.mul_sub_left_distrib, h4, mul_one]
        omega
      have hcast : (s : ZMod (2 ^ p - 1)) = ((2 ^ j * r : ℕ) : ZMod (2 ^ p - 1)) := by
        simpa [Nat.cast_mul, Nat.cast_pow] using hs_mod
      have hval := congr_arg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hprod_lt] at hval
      have heven : Even s := by
        rw [hval]
        rcases j with _ | j'
        · omega
        · rw [pow_succ']; exact ⟨2 ^ j' * r, by ring⟩
      exact (Nat.not_even_iff_odd.mpr hs_odd) heven

end MersennePrimes.Rank2Artin
