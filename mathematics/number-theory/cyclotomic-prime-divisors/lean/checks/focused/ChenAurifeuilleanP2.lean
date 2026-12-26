module

public import checks.focused.ChenCyclotomicP2
public import MersennePrimes.AuriOrder
public import MersennePrimes.AuriTriple
import PaperLib.NumberTheory.Sieve.LogIntegralEquidistribution
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic

/-!
# Unconditional Elementary `u = 8` Aurifeuillean Chen `P₂` & Full Artin Dichotomy

Extends the elementary `u = 8` Chen linear-sieve + switching Bombieri–Vinogradov method
(`ChenSwitchingBV`, `ChenCyclotomicP2`) to the Aurifeuillean congruence class `q ≡ 5 (mod 32)`,
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `chen_primes_mod_32_lower`: there exists `c > 0` such that eventually for large `X`,
   at least `c * X / (Real.log X) ^ 2` primes `q ≤ X` with `q ≡ 5 (mod 32)` have
   `n = (q - 1) / 4` squarefree, `ω(n) ≤ 2`, and every prime factor `> ⌊((X + 1) / 2) ^ (1 / 8)⌋₊`.
2. `chen_aurifeuillean_artin_dichotomy`: **either** infinitely many prime exponents `p` satisfy
   `3 ≤ (Nat.cyclotomicEval (4 * p) 2).primeFactors.card` (i.e. `2^(2p) + 1` has at least 4
   distinct prime factors), **or** Artin's Primitive Root Conjecture holds for base `2` with
   at least `c * X / (Real.log X) ^ 2` primes `q ≤ X` (`q ≡ 5 (mod 32)`, `factorOrder q = q - 1`,
   and `3 ≤ (Nat.cyclotomicEval (q - 1) 2).primeFactors.card`).
3. `chen_aurifeuillean_p2_unconditional`: unconditionally, there exists `c > 0` such that
   eventually for large `X`, at least `c * X ^ (1 / 2) / (Real.log X) ^ (3 / 2)` distinct
   normalized cyclotomic values `primitiveValue m` with `0 < m < X`, `m % 8 = 4`,
   `m.primeFactors.card ≤ 3` satisfy `3 ≤ (primitiveValue m).primeFactors.card`.
-/

public section
noncomputable section

namespace MersennePrimes.ChenAurifeuilleanP2

open Real Finset Filter MersennePrimes MersennePrimes.LinearSieve MersennePrimes.ChenSwitching
open MersennePrimes.ChenCyclotomicP2 MersennePrimes.Goldfeld
open scoped Classical Topology

/-! ### 1. CRT Helpers for `q ≡ 5 (mod 32)` and `n ≡ 1 (mod 8)` -/

/-- Chinese Remainder equivalence for `q % 32 = 5 ∧ d ∣ (q - 1) / 4` with odd `d`. -/
lemma exists_crt_mod_32_mul_odd {d : ℕ} (hd : Odd d) :
    ∃ a : ℕ, a.Coprime (32 * d) ∧ (32 * d).totient = 16 * d.totient ∧
      ∀ q : ℕ, (q % 32 = 5 ∧ d ∣ (q - 1) / 4) ↔ q % (32 * d) = a % (32 * d) := by
  have hd_pos : 0 < d := by rcases hd with ⟨k, rfl⟩; omega
  have h2_cop_d : Nat.Coprime 2 d := hd.coprime_two_left
  have h4_cop_d : Nat.Coprime 4 d := by
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2_cop_d.pow_left 2
  have h32_cop_d : Nat.Coprime 32 d := by
    simpa [show (32 : ℕ) = 2 ^ 5 by norm_num] using h2_cop_d.pow_left 5
  let crt := Nat.chineseRemainder h32_cop_d 5 1
  have ha32 : crt.val % 32 = 5 := by simpa [Nat.ModEq] using crt.property.1
  have had : crt.val ≡ 1 [MOD d] := crt.property.2
  have ha_cop32 : crt.val.Coprime 32 := by
    have h2a : crt.val.Coprime 2 := (Nat.odd_iff.mpr (by omega : crt.val % 2 = 1)).coprime_two_right
    simpa [show (32 : ℕ) = 2 ^ 5 by norm_num] using h2a.pow_right 5
  have ha_copd : crt.val.Coprime d := by
    have h1 : Nat.gcd crt.val d = Nat.gcd 1 d := Nat.ModEq.gcd_eq had
    simp [Nat.Coprime, h1]
  have htot : (32 * d).totient = 16 * d.totient := by
    rw [Nat.totient_mul h32_cop_d, show (32 : ℕ).totient = 16 by decide]
  refine ⟨crt.val, ha_cop32.mul_right ha_copd, htot, fun q ↦ ?_⟩
  have h1 : q % 32 = 5 ↔ q ≡ crt.val [MOD 32] := by rw [Nat.ModEq, ha32]
  have h2 : (q % 32 = 5 ∧ d ∣ (q - 1) / 4) ↔ (q % 32 = 5 ∧ q ≡ crt.val [MOD d]) := by
    refine and_congr_right fun hq32 ↦ ?_
    have hq1 : 1 ≤ q := by omega
    have hquar : 4 * ((q - 1) / 4) = q - 1 := by omega
    have hdvd_iff : d ∣ (q - 1) / 4 ↔ d ∣ q - 1 :=
      ⟨fun h ↦ hquar ▸ dvd_mul_of_dvd_right h 4,
       fun h ↦ h4_cop_d.symm.dvd_of_dvd_mul_left (hquar.symm ▸ h)⟩
    have hmod_iff : d ∣ q - 1 ↔ q ≡ 1 [MOD d] := by
      rw [← Nat.modEq_iff_dvd' hq1]
      exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    exact hdvd_iff.trans (hmod_iff.trans ⟨fun h ↦ h.trans had.symm, fun h ↦ h.trans had⟩)
  rw [h2, h1]
  exact Nat.modEq_and_modEq_iff_modEq_mul h32_cop_d

/-- Chinese Remainder equivalence for `n % 8 = 1 ∧ d ∣ 4 * n + 1` with odd `d`. -/
lemma exists_crt_mod_8_mul_odd {d : ℕ} (hd : Odd d) :
    ∃ a : ℕ, a.Coprime (8 * d) ∧ (8 * d).totient = 4 * d.totient ∧
      ∀ n : ℕ, (n % 8 = 1 ∧ d ∣ 4 * n + 1) ↔ n % (8 * d) = a % (8 * d) := by
  have hd_pos : 0 < d := by rcases hd with ⟨k, rfl⟩; omega
  have h2_cop_d : Nat.Coprime 2 d := hd.coprime_two_left
  have h4_cop_d : Nat.Coprime 4 d := by
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using h2_cop_d.pow_left 2
  have h8_cop_d : Nat.Coprime 8 d := by
    simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2_cop_d.pow_left 3
  -- Explicit solution `b` to `d ∣ 4 * b + 1` for odd `d = 2 * k + 1`:
  rcases hd with ⟨k, rfl⟩
  let b : ℕ := if k % 2 = 0 then k / 2 else (k + (2 * k + 1)) / 2
  have hb_dvd : (2 * k + 1) ∣ 4 * b + 1 := by
    dsimp only [b]
    split_ifs with hk
    · exact ⟨1, by omega⟩
    · exact ⟨3, by omega⟩
  have hb_cop : b.Coprime (2 * k + 1) := by
    refine Nat.coprime_of_dvd' fun p hp hpb hpd ↦ ?_
    have h4b : p ∣ 4 * b := dvd_mul_of_dvd_right hpb 4
    have h4b1 : p ∣ 4 * b + 1 := hpd.trans hb_dvd
    have : p ∣ (4 * b + 1) - 4 * b := Nat.dvd_sub h4b1 h4b
    simpa using this
  let crt := Nat.chineseRemainder h8_cop_d 1 b
  have ha8 : crt.val % 8 = 1 := by simpa [Nat.ModEq] using crt.property.1
  have had : crt.val ≡ b [MOD 2 * k + 1] := crt.property.2
  have ha_cop8 : crt.val.Coprime 8 := by
    have h2a : crt.val.Coprime 2 := (Nat.odd_iff.mpr (by omega : crt.val % 2 = 1)).coprime_two_right
    simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2a.pow_right 3
  have ha_copd : crt.val.Coprime (2 * k + 1) := by
    have h1 : Nat.gcd crt.val (2 * k + 1) = Nat.gcd b (2 * k + 1) := Nat.ModEq.gcd_eq had
    rw [Nat.Coprime, h1]; exact hb_cop
  have htot : (8 * (2 * k + 1)).totient = 4 * (2 * k + 1).totient := by
    rw [Nat.totient_mul h8_cop_d, show (8 : ℕ).totient = 4 by decide]
  refine ⟨crt.val, ha_cop8.mul_right ha_copd, htot, fun n ↦ ?_⟩
  have h1 : n % 8 = 1 ↔ n ≡ crt.val [MOD 8] := by rw [Nat.ModEq, ha8]
  have hdvd_iff : (2 * k + 1) ∣ 4 * n + 1 ↔ n ≡ b [MOD 2 * k + 1] := by
    constructor
    · intro h
      have h4eq : 4 * n ≡ 4 * b [MOD 2 * k + 1] := by
        have h1' : 4 * n + 1 ≡ 0 [MOD 2 * k + 1] := Nat.modEq_zero_iff_dvd.mpr h
        have h2' : 4 * b + 1 ≡ 0 [MOD 2 * k + 1] := Nat.modEq_zero_iff_dvd.mpr hb_dvd
        exact Nat.ModEq.add_right_cancel' 1 (h1'.trans h2'.symm)
      exact Nat.ModEq.cancel_left_of_coprime h4_cop_d.symm h4eq
    · intro h
      have h4eq : 4 * n + 1 ≡ 4 * b + 1 [MOD 2 * k + 1] := (h.mul_left 4).add_right 1
      exact Nat.modEq_zero_iff_dvd.mp (h4eq.trans (Nat.modEq_zero_iff_dvd.mpr hb_dvd))
  have h2 : (n % 8 = 1 ∧ (2 * k + 1) ∣ 4 * n + 1) ↔
      (n % 8 = 1 ∧ n ≡ crt.val [MOD 2 * k + 1]) :=
    and_congr_right fun _ ↦
      hdvd_iff.trans ⟨fun h ↦ h.trans had.symm, fun h ↦ h.trans had⟩
  rw [h2, h1]
  exact Nat.modEq_and_modEq_iff_modEq_mul h8_cop_d

/-! ### 2. Term 1 Lower Bound for `q ≡ 5 (mod 32)` -/

private lemma chen_term1_mod32_decompose {X D : ℝ} {z₀ Q : ℕ} {w : ℕ → ℝ}
    (hX2 : 2 ≤ X)
    (hw_abs : ∀ d : ℕ, |w d| ≤ 1)
    (hw_le_D : ∀ d : ℕ, D ≤ (d : ℝ) → w d = 0)
    (hw_moeb : ∀ m : ℕ, ∑ d ∈ (Nat.gcd m (oddProd z₀)).divisors, w d ≤
      if Nat.Coprime m (oddProd z₀) then (1 : ℝ) else 0)
    (h32D_le_Q : 32 * D ≤ (Q : ℝ) + 1) :
    (TauCeti.Real.logIntegral X / 16) *
        (∑ d ∈ (oddProd z₀).divisors, w d * (1 / (d.totient : ℝ))) -
      ∑ q ∈ Finset.Icc 1 Q, Nat.maxPrimeCountingLiModErrorInterval X q ≤
      (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
        q.Prime ∧ q % 32 = 5 ∧ Nat.Coprime ((q - 1) / 4) (oddProd z₀)).card : ℝ) := by
  let S32 := (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ q.Prime ∧ q % 32 = 5
  have hcard_eq : (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
        q.Prime ∧ q % 32 = 5 ∧ Nat.Coprime ((q - 1) / 4) (oddProd z₀)).card : ℝ) =
      ∑ q ∈ S32, if Nat.Coprime ((q - 1) / 4) (oddProd z₀) then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext q; simp only [S32, Finset.mem_filter]; tauto
  have hswap : (∑ q ∈ S32, ∑ d ∈ (Nat.gcd ((q - 1) / 4) (oddProd z₀)).divisors, w d) =
      ∑ d ∈ (oddProd z₀).divisors,
        w d * (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
          q.Prime ∧ q % 32 = 5 ∧ d ∣ (q - 1) / 4).card : ℝ) := by
    have h1 : ∀ q ∈ S32,
        (∑ d ∈ (Nat.gcd ((q - 1) / 4) (oddProd z₀)).divisors, w d) =
          ∑ d ∈ (oddProd z₀).divisors, if d ∣ (q - 1) / 4 then w d else 0 := fun q _ ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hd1, hd2⟩, _⟩; exact ⟨⟨hd2, (oddProd_pos z₀).ne'⟩, hd1⟩
      · rintro ⟨⟨hd2, _⟩, hd1⟩
        exact ⟨⟨hd1, hd2⟩, (Nat.gcd_pos_of_pos_right _ (oddProd_pos z₀)).ne'⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine congrArg (fun s : Finset ℕ ↦ w d * (s.card : ℝ)) ?_
    ext q; simp only [S32, Finset.mem_filter]; tauto
  have hsieve_le : (∑ d ∈ (oddProd z₀).divisors,
        w d * (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
          q.Prime ∧ q % 32 = 5 ∧ d ∣ (q - 1) / 4).card : ℝ)) ≤
      (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
        q.Prime ∧ q % 32 = 5 ∧ Nat.Coprime ((q - 1) / 4) (oddProd z₀)).card : ℝ) := by
    rw [hcard_eq, ← hswap]
    exact Finset.sum_le_sum fun q _ ↦ hw_moeb ((q - 1) / 4)
  have hper : ∀ d ∈ (oddProd z₀).divisors,
      w d * ((TauCeti.Real.logIntegral X / 16) * (1 / (d.totient : ℝ))) -
      w d * (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
        q.Prime ∧ q % 32 = 5 ∧ d ∣ (q - 1) / 4).card : ℝ) ≤
      if (d : ℝ) < D then Nat.maxPrimeCountingLiModErrorInterval X (32 * d) else 0 := fun d hd ↦ by
    by_cases hdD : (d : ℝ) < D
    · simp only [hdD, ↓reduceIte]
      have hd_dvd : d ∣ oddProd z₀ := Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      obtain ⟨a, ha_cop, h32d_tot, ha_iff⟩ := exists_crt_mod_32_mul_odd (odd_of_dvd_oddProd hd_dvd)
      have hcnt : ((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
            q.Prime ∧ q % 32 = 5 ∧ d ∣ (q - 1) / 4).card =
          Nat.primeCountingMod X (32 * d) (a : ℤ) := by
        rw [← card_primes_mod_eq_primeCountingMod]
        congr 1; ext q; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hI, hP, h32, hdd⟩ ↦ ⟨hI, hP, (ha_iff q).mp ⟨h32, hdd⟩⟩,
               fun ⟨hI, hP, hm⟩ ↦ ⟨hI, hP, (ha_iff q).mpr hm⟩⟩
      rw [hcnt, ← mul_sub]
      have hrew : (TauCeti.Real.logIntegral X / 16) * (1 / (d.totient : ℝ)) =
          TauCeti.Real.logIntegral X / ((32 * d).totient : ℝ) := by
        rw [h32d_tot]; push_cast; ring
      rw [hrew]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_sub_comm]
      have hcopZ : IsCoprime (a : ℤ) ((32 * d : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr ha_cop
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw_abs d)).trans
        (Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModErrorInterval
          hX2 le_rfl (by omega) hcopZ)
    · simp only [hdD, ↓reduceIte, hw_le_D d (not_lt.mp hdD), zero_mul, sub_self, le_refl]
  have hdiff := Finset.sum_le_sum hper
  rw [Finset.sum_sub_distrib] at hdiff
  have hmain_eq : ∑ d ∈ (oddProd z₀).divisors,
        w d * ((TauCeti.Real.logIntegral X / 16) * (1 / (d.totient : ℝ))) =
      (TauCeti.Real.logIntegral X / 16) *
        ∑ d ∈ (oddProd z₀).divisors, w d * (1 / (d.totient : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrem_le : ∑ d ∈ (oddProd z₀).divisors,
        (if (d : ℝ) < D then Nat.maxPrimeCountingLiModErrorInterval X (32 * d) else 0) ≤
      ∑ q ∈ Finset.Icc 1 Q, Nat.maxPrimeCountingLiModErrorInterval X q := by
    rw [← Finset.sum_filter]
    let S : Finset ℕ := (oddProd z₀).divisors.filter fun d : ℕ ↦ (d : ℝ) < D
    have hinj : Set.InjOn (fun d : ℕ ↦ 32 * d) (S : Set ℕ) := fun a _ b _ h ↦ by dsimp at h; omega
    have hsub : S.image (fun d ↦ 32 * d) ⊆ Finset.Icc 1 Q := fun q hq ↦ by
      rcases Finset.mem_image.mp hq with ⟨d, hd, rfl⟩
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
      have hd_lt : (d : ℝ) < D := (Finset.mem_filter.mp hd).2
      have h32d_lt : (32 * d : ℕ) < Q + 1 := by
        have : ((32 * d : ℕ) : ℝ) < (Q : ℝ) + 1 := by push_cast; linarith
        exact_mod_cast this
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc ∑ d ∈ S, Nat.maxPrimeCountingLiModErrorInterval X (32 * d)
        = ∑ q ∈ S.image (fun d ↦ 32 * d), Nat.maxPrimeCountingLiModErrorInterval X q :=
          (Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)).symm
      _ ≤ ∑ q ∈ Finset.Icc 1 Q, Nat.maxPrimeCountingLiModErrorInterval X q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            Nat.maxPrimeCountingLiModErrorInterval_nonneg X _
  linarith

private lemma bv_sum_le_eps_div16 {X C_bv C_M ε δ : ℝ} {Q : ℕ}
    (hX_pos : 0 < X) (hX2 : 2 ≤ X) (hlogX_pos : 0 < Real.log X)
    (hCbv : 0 < C_bv) (hCM : 0 < C_M) (_hε : 0 < ε) (hδ : 0 < δ)
    (hde : 400 * δ ≤ ε)
    (hbig : 10 ^ 6 * (C_M + C_bv + 1) / (cOdd * δ) ≤ Real.log X)
    (hQ_le : (Q : ℝ) ≤ X ^ (1 / 2 - δ / 2))
    (hBV : ∀ x : ℝ, 2 ≤ x → ∀ Q' : ℝ, Q' ≤ x ^ (1 / 2 - δ / 2) / (Real.log x) ^ (0 : ℝ) →
      ∑ q ∈ Finset.Icc 1 ⌊Q'⌋₊, Nat.maxPrimeCountingLiModErrorInterval x q ≤
        C_bv * x / (Real.log x) ^ (3 : ℝ)) :
    ∑ q ∈ Finset.Icc 1 Q, Nat.maxPrimeCountingLiModErrorInterval X q ≤
      (ε / 2) * (cOdd / 16) * X / (Real.log X) ^ 2 := by
  have hc := cOdd_pos
  have hQ_le' : (Q : ℝ) ≤ X ^ (1 / 2 - δ / 2) / (Real.log X) ^ (0 : ℝ) := by simpa using hQ_le
  have hbv1 := hBV X hX2 (Q : ℝ) hQ_le'
  rw [Nat.floor_natCast, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hbv1
  have hbig' := (div_le_iff₀ (mul_pos hc hδ)).mp hbig
  have hstep : C_bv * X / (Real.log X) ^ 3 ≤ (ε / 2) * (cOdd / 16) * X / (Real.log X) ^ 2 := by
    rw [show (Real.log X) ^ 3 = (Real.log X) ^ 2 * Real.log X by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : C_bv ≤ (ε / 2) * (cOdd / 16) * Real.log X := by
      have h2 : 10 ^ 6 * C_bv ≤ cOdd * δ * Real.log X := by linarith
      have h3' : 400 * (cOdd * δ * Real.log X) ≤ ε * (cOdd * Real.log X) := by
        have hcl : 0 ≤ cOdd * Real.log X := by positivity
        nlinarith only [hde, hcl]
      linarith
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ X * (Real.log X) ^ 2 by positivity)
    linarith [show X * (Real.log X) ^ 2 * C_bv = C_bv * X * (Real.log X) ^ 2 by ring,
      show X * (Real.log X) ^ 2 * ((ε / 2) * (cOdd / 16) * Real.log X) =
        (ε / 2) * (cOdd / 16) * X * ((Real.log X) ^ 2 * Real.log X) by ring]
  exact hbv1.trans hstep

private lemma chen_term1_mod32_main_lb {X D C_err C_M C_bv ε δ : ℝ} {z₀ : ℕ} {w : ℕ → ℝ}
    (hX_pos : 0 < X) (hX2 : 2 ≤ X) (hlogX : 64 ≤ Real.log X)
    (hCerr : 0 < C_err) (hCM : 0 < C_M) (hCbv : 0 < C_bv)
    (hδ : 0 < δ) (hδ_100 : δ ≤ 1 / 100) (hδ_eps : δ ≤ ε / 400)
    (hz₀_ge3 : 3 ≤ z₀)
    (hlogz₀_le : Real.log (z₀ : ℝ) ≤ (1 / 8 : ℝ) * Real.log X)
    (hlogz₀_ge : (1 / 8 : ℝ) * Real.log X - 2 ≤ Real.log (z₀ : ℝ))
    (hlogD : Real.log D = (1 / 2 - δ) * Real.log X)
    (hbig : 10 ^ 6 * (C_M + C_bv + 1) / (cOdd * δ) ≤ Real.log X)
    (hbigD : (10 ^ 5 * C_err / δ) ^ (10 : ℝ) ≤ Real.log X)
    (hli_lb : (1 - δ) * X / Real.log X ≤ TauCeti.Real.logIntegral X)
    (hMert : ∀ x : ℝ, 3 ≤ x → |oddDensity ⌊x⌋₊ - cOdd / Real.log x| ≤ C_M / (Real.log x) ^ 2)
    (hw_sum : (fbar (Real.log D / Real.log (z₀ : ℝ)) -
      C_err * hMinus (Real.log D / Real.log (z₀ : ℝ)) / (Real.log D) ^ (1 / 10 : ℝ)) * oddDensity z₀ ≤
      ∑ d ∈ (oddProd z₀).divisors, w d * (1 / (d.totient : ℝ))) :
    (8 * (1 - d4_bar) - ε / 2) * (cOdd / 16) * X / (Real.log X) ^ 2 ≤
      (TauCeti.Real.logIntegral X / 16) *
        ∑ d ∈ (oddProd z₀).divisors, w d * (1 / (d.totient : ℝ)) := by
  have hc := cOdd_pos
  have hlogX_pos : 0 < Real.log X := by linarith
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := by linarith
  set s₁ : ℝ := Real.log D / Real.log (z₀ : ℝ)
  have hs₁_ge : 4 - 8 * δ ≤ s₁ := by
    dsimp only [s₁]; rw [le_div_iff₀ hlogz₀_pos, hlogD]
    have h1 : (4 - 8 * δ) * Real.log (z₀ : ℝ) ≤ (4 - 8 * δ) * ((1 / 8 : ℝ) * Real.log X) :=
      mul_le_mul_of_nonneg_left hlogz₀_le (by linarith)
    linarith
  have hs₁_ge2 : 2 ≤ s₁ := by linarith
  have hfbar_s1 : 1 - d4_bar - 16 * δ ≤ fbar s₁ := by
    have hstep1 := fbar_near_four (s := 4 - 8 * δ) (by linarith) (by linarith)
    have hmono := fbar_monotone (Set.mem_Ici.mpr (by linarith : (2 : ℝ) ≤ 4 - 8 * δ))
      (Set.mem_Ici.mpr hs₁_ge2) hs₁_ge
    linarith
  have hhMinus_le : hMinus s₁ ≤ 4 := by
    have hm := hMinus_antitone (a := 2) (b := s₁) (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr hs₁_ge2) hs₁_ge2
    have h2 : hMinus 2 ≤ 4 := by
      unfold hMinus; simp only [show (2 : ℝ) < 3 by norm_num, ↓reduceIte]
      linarith [Real.log_two_lt_d9]
    linarith
  have hbig' := (div_le_iff₀ (mul_pos hc hδ)).mp hbig
  have hV_lb : (8 * (1 - δ)) * (cOdd / Real.log X) ≤ oddDensity z₀ := by
    have h1 : cOdd / Real.log (z₀ : ℝ) - C_M / (Real.log (z₀ : ℝ)) ^ 2 ≤ oddDensity z₀ := by
      have h := (abs_le.mp (hMert (z₀ : ℝ) (by exact_mod_cast hz₀_ge3))).1
      rw [Nat.floor_natCast] at h; linarith
    have hinv_ge : 8 * (cOdd / Real.log X) ≤ cOdd / Real.log (z₀ : ℝ) := by
      have h := div_le_div_of_nonneg_left hc.le hlogz₀_pos hlogz₀_le
      linarith [show cOdd / ((1 / 8 : ℝ) * Real.log X) = 8 * (cOdd / Real.log X) by ring]
    have h2 : C_M / (Real.log (z₀ : ℝ)) ^ 2 ≤ 8 * δ * (cOdd / Real.log X) := by
      have hlogz_big : (1 / 12 : ℝ) * Real.log X ≤ Real.log (z₀ : ℝ) := by linarith
      rw [div_le_iff₀ (sq_pos_of_pos hlogz₀_pos)]
      have hsq : (1 / 144 : ℝ) * (Real.log X) ^ 2 ≤ (Real.log (z₀ : ℝ)) ^ 2 := by nlinarith
      have h3 : 8 * δ * (cOdd / Real.log X) * ((1 / 144 : ℝ) * (Real.log X) ^ 2) =
          (1 / 18 : ℝ) * (cOdd * δ * Real.log X) := by field_simp [hlogX_pos.ne']; ring
      have h4 : (8 * δ * (cOdd / Real.log X)) * ((1 / 144 : ℝ) * (Real.log X) ^ 2) ≤
          (8 * δ * (cOdd / Real.log X)) * (Real.log (z₀ : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      linarith [hbig', hCM]
    linarith
  have hlogD10 : C_err * hMinus s₁ / (Real.log D) ^ (1 / 10 : ℝ) ≤ δ := by
    have hlogD_ge : (1 / 4 : ℝ) * Real.log X ≤ Real.log D := by
      rw [hlogD]; nlinarith only [hlogX, hδ, hδ_100]
    have hpow : (10 ^ 5 * C_err / δ) / 4 ≤ (Real.log D) ^ (1 / 10 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hbigD (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_mul (by positivity), show (10 : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] at h1
      have h2 := Real.rpow_le_rpow (by positivity) hlogD_ge (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [Real.mul_rpow (by norm_num) hlogX_pos.le] at h2
      have h14 : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 / 10 : ℝ) := by
        have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) (by norm_num : (1 / 10 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at h
      have h3 := mul_le_mul_of_nonneg_right h14 (Real.rpow_nonneg hlogX_pos.le (1 / 10 : ℝ))
      have h4 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      linarith
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
    have h1 : 4 * C_err ≤ δ * ((10 ^ 5 * C_err / δ) / 4) := by field_simp [hδ.ne']; linarith
    have h2 : C_err * hMinus s₁ ≤ 4 * C_err := by nlinarith only [hCerr, hhMinus_le]
    nlinarith only [h1, h2, hpow, hδ]
  have hsieve_lb : (1 - d4_bar - 17 * δ) * (8 * (1 - δ)) * (cOdd / Real.log X) ≤
      ∑ d ∈ (oddProd z₀).divisors, w d * (1 / (d.totient : ℝ)) := by
    have h1 : 1 - d4_bar - 17 * δ ≤ fbar s₁ - C_err * hMinus s₁ / (Real.log D) ^ (1 / 10 : ℝ) := by
      linarith
    have hnn : 0 ≤ 1 - d4_bar - 17 * δ := by unfold d4_bar; linarith
    have h1d : 0 ≤ 1 - δ := by linarith
    have h2 := mul_le_mul h1 hV_lb (by positivity) (by linarith)
    linarith [hw_sum, show (1 - d4_bar - 17 * δ) * (8 * (1 - δ) * (cOdd / Real.log X)) =
      (1 - d4_bar - 17 * δ) * (8 * (1 - δ)) * (cOdd / Real.log X) by ring]
  have hli_div : ((1 - δ) * X / Real.log X) / 16 ≤ TauCeti.Real.logIntegral X / 16 :=
    div_le_div_of_nonneg_right hli_lb (by norm_num)
  have h1d : 0 ≤ 1 - δ := by linarith
  have hnn : 0 ≤ 1 - d4_bar - 17 * δ := by unfold d4_bar; linarith
  have hli0 : 0 ≤ TauCeti.Real.logIntegral X := TauCeti.Real.logIntegral_nonneg hX2
  have hprod := mul_le_mul hli_div hsieve_lb (by positivity) (by positivity)
  have hrew : ((1 - δ) * X / Real.log X) / 16 *
        ((1 - d4_bar - 17 * δ) * (8 * (1 - δ)) * (cOdd / Real.log X)) =
      ((1 - δ) ^ 2 * (8 * (1 - d4_bar - 17 * δ))) * ((cOdd / 16) * X / (Real.log X) ^ 2) := by ring
  have hcoef : 8 * (1 - d4_bar) - ε / 2 ≤ (1 - δ) ^ 2 * (8 * (1 - d4_bar - 17 * δ)) := by
    have hd4_ge : (0 : ℝ) ≤ 1 - d4_bar := by unfold d4_bar; norm_num
    have hd4_le : 1 - d4_bar ≤ 1 := by unfold d4_bar; norm_num
    have h1 : (1 - δ) ^ 2 ≥ 1 - 2 * δ := by nlinarith
    have h2 : (1 - 2 * δ) * (8 * (1 - d4_bar - 17 * δ)) ≥ 8 * (1 - d4_bar) - 160 * δ := by
      nlinarith only [hδ, hδ_100, hd4_ge, hd4_le]
    have h3 : (1 - δ) ^ 2 * (8 * (1 - d4_bar - 17 * δ)) ≥
        (1 - 2 * δ) * (8 * (1 - d4_bar - 17 * δ)) :=
      mul_le_mul_of_nonneg_right h1 (by unfold d4_bar; linarith)
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ (cOdd / 16) * X / (Real.log X) ^ 2 by positivity)
  rw [hrew] at hprod
  linarith [show (8 * (1 - d4_bar) - ε / 2) * ((cOdd / 16) * X / (Real.log X) ^ 2) =
    (8 * (1 - d4_bar) - ε / 2) * (cOdd / 16) * X / (Real.log X) ^ 2 by ring]

/-- **Term 1 Lower Bound (`q ≡ 5 (mod 32)`)**: with `z₀ = ⌊((X + 1) / 2) ^ (1 / 8)⌋₊`,
eventually `(8 * (1 - d4_bar) - ε) * (cOdd / 16) * X / (log X)^2 ≤ |Term 1|`. -/
lemma chen_term1_lower_mod32 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop,
      let z₀ := ⌊((X + 1) / 2) ^ (1 / 8 : ℝ)⌋₊
      (8 * (1 - d4_bar) - ε) * (cOdd / 16) * X / (Real.log X) ^ 2 ≤
        (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
          q.Prime ∧ q % 32 = 5 ∧ Nat.Coprime ((q - 1) / 4) (oddProd z₀)).card : ℝ) := by
  obtain ⟨C_err, hCerr, hLower⟩ := exists_linear_sieve_lower
  obtain ⟨C_M, hCM, hMert⟩ := exists_oddDensity_mertens
  have hc := cOdd_pos
  set δ : ℝ := min (1 / 100 : ℝ) (ε / 400)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_100 : δ ≤ 1 / 100 := min_le_left _ _
  have hδ_eps : δ ≤ ε / 400 := min_le_right _ _
  obtain ⟨C_bv, hCbv, hBV⟩ :=
    (Nat.elliottHalberstamAt_of_lt_half (ϑ := 1 / 2 - δ / 2) (by linarith)).sum_le_of_le_div_rpow_log
      (A := 3) (B := 0) (by norm_num) le_rfl
  have hli := TauCeti.Real.tendsto_logIntegral_mul_log_div_atTop
  filter_upwards [
    hli.eventually (Ioi_mem_nhds (by linarith : 1 - δ < (1 : ℝ))),
    eventually_ge_atTop (Real.exp (max 64 (max (10 ^ 6 * (C_M + C_bv + 1) / (cOdd * δ))
      ((10 ^ 5 * C_err / δ) ^ (10 : ℝ))))),
    eventually_ge_atTop ((64 : ℝ) ^ (2 / δ))] with X hliX hXexp hX64
  intro z₀
  have hlogX_max : max 64 (max (10 ^ 6 * (C_M + C_bv + 1) / (cOdd * δ))
      ((10 ^ 5 * C_err / δ) ^ (10 : ℝ))) ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hXexp
  have hlogX : 64 ≤ Real.log X := (le_max_left _ _).trans hlogX_max
  have hlogX_pos : 0 < Real.log X := by linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXexp
  have hX2 : 2 ≤ X := by
    have : Real.exp 1 ≤ X := (Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ 64)).trans
      ((Real.exp_le_exp.mpr (le_max_left _ _)).trans hXexp)
    linarith [Real.exp_one_gt_two]
  set Y : ℝ := (X + 1) / 2
  have hY_pos : 0 < Y := by dsimp [Y]; linarith
  have hY_le_X : Y ≤ X := by dsimp [Y]; linarith
  have hY_ge_half : X / 2 ≤ Y := by dsimp [Y]; linarith
  have hlogY_le : Real.log Y ≤ Real.log X := Real.log_le_log hY_pos hY_le_X
  have hlogY_ge : Real.log X - 1 ≤ Real.log Y := by
    have h1 := Real.log_le_log (by positivity) hY_ge_half
    rw [Real.log_div hX_pos.ne' two_ne_zero] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  set D : ℝ := X ^ (1 / 2 - δ)
  have hz₀_ge3 : 3 ≤ z₀ := Nat.le_floor <| by
    have h1 : Real.exp 7 ≤ Y ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hY_pos]; exact Real.exp_le_exp.mpr (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 7 := by
      have h22 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
      rw [← Real.exp_nat_mul] at h22; norm_num at h22
      linarith [Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 7)]
    push_cast; exact h3.trans h1
  have hz₀_le : (z₀ : ℝ) ≤ X ^ (1 / 8 : ℝ) :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow hY_pos.le hY_le_X (by norm_num))
  have hz₀_r : Y ^ (1 / 8 : ℝ) / 2 ≤ (z₀ : ℝ) := by
    have h2 : (2 : ℝ) ≤ Y ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hY_pos]
      linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log Y * (1 / 8))]
    linarith [Nat.lt_floor_add_one (Y ^ (1 / 8 : ℝ))]
  have hD_ge2 : 2 ≤ D := by
    dsimp only [D]; rw [Real.rpow_def_of_pos hX_pos]
    have h1 : (1 : ℝ) ≤ Real.log X * (1 / 2 - δ) := by nlinarith only [hlogX, hδ, hδ_100]
    linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr h1]
  have hlogD : Real.log D = (1 / 2 - δ) * Real.log X := by
    dsimp only [D]; rw [Real.log_rpow hX_pos]
  have hlogz₀_le : Real.log (z₀ : ℝ) ≤ (1 / 8 : ℝ) * Real.log X := by
    have h := Real.log_le_log (by positivity) hz₀_le
    rwa [Real.log_rpow hX_pos] at h
  have hlogz₀_ge : (1 / 8 : ℝ) * Real.log X - 2 ≤ Real.log (z₀ : ℝ) := by
    have h := Real.log_le_log (by positivity) hz₀_r
    rw [Real.log_div (by positivity) two_ne_zero, Real.log_rpow hY_pos] at h
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := by linarith
  set s₁ : ℝ := Real.log D / Real.log (z₀ : ℝ)
  have hs₁_ge2 : 2 ≤ s₁ := by
    dsimp only [s₁]; rw [le_div_iff₀ hlogz₀_pos, hlogD]
    have h1 : (4 - 8 * δ) * Real.log (z₀ : ℝ) ≤ (4 - 8 * δ) * ((1 / 8 : ℝ) * Real.log X) :=
      mul_le_mul_of_nonneg_left hlogz₀_le (by linarith)
    nlinarith only [h1, hlogX_pos, hlogz₀_pos, hδ, hδ_100]
  obtain ⟨w, hw_abs, _, hw_le_D, hw_moeb, hw_sum⟩ := hLower z₀ D (by omega) hD_ge2 hs₁_ge2
  set Q : ℕ := ⌊X ^ (1 / 2 - δ / 2)⌋₊
  have h32D_le_Q : 32 * D ≤ (Q : ℝ) + 1 := by
    have h32 : (32 : ℝ) ≤ X ^ (δ / 2) := by
      have h64 := Real.rpow_le_rpow (by positivity) hX64 (by positivity : 0 ≤ δ / 2)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64),
        show (2 / δ) * (δ / 2) = 1 by field_simp [hδ.ne'], Real.rpow_one] at h64
      linarith
    have h1 := mul_le_mul_of_nonneg_right h32 (Real.rpow_nonneg hX_pos.le (1 / 2 - δ))
    rw [← Real.rpow_add hX_pos, show δ / 2 + (1 / 2 - δ) = 1 / 2 - δ / 2 by ring] at h1
    linarith [Nat.lt_floor_add_one (X ^ (1 / 2 - δ / 2))]
  have hdecomp := chen_term1_mod32_decompose hX2 hw_abs hw_le_D hw_moeb h32D_le_Q
  have hli_lb : (1 - δ) * X / Real.log X ≤ TauCeti.Real.logIntegral X := by
    have h1 := (lt_div_iff₀ hX_pos).mp hliX
    rw [div_le_iff₀ hlogX_pos]; linarith
  have hbig : 10 ^ 6 * (C_M + C_bv + 1) / (cOdd * δ) ≤ Real.log X :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hlogX_max)
  have hbigD : (10 ^ 5 * C_err / δ) ^ (10 : ℝ) ≤ Real.log X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hlogX_max)
  have hmain_lb := chen_term1_mod32_main_lb hX_pos hX2 hlogX hCerr hCM hCbv hδ hδ_100 hδ_eps
    hz₀_ge3 hlogz₀_le hlogz₀_ge hlogD hbig hbigD hli_lb hMert hw_sum
  have hbv_ub : ∑ q ∈ Finset.Icc 1 Q, Nat.maxPrimeCountingLiModErrorInterval X q ≤
      (ε / 2) * (cOdd / 16) * X / (Real.log X) ^ 2 :=
    bv_sum_le_eps_div16 hX_pos hX2 hlogX_pos hCbv hCM hε hδ (by linarith) hbig
      (Nat.floor_le (by positivity)) hBV
  linarith [hdecomp, hmain_lb, hbv_ub,
    show (8 * (1 - d4_bar) - ε / 2) * (cOdd / 16) * X / (Real.log X) ^ 2 -
      (ε / 2) * (cOdd / 16) * X / (Real.log X) ^ 2 =
      (8 * (1 - d4_bar) - ε) * (cOdd / 16) * X / (Real.log X) ^ 2 by ring]

/-! ### 3. Term 2 Upper Bound for `q ≡ 5 (mod 32)` -/

private lemma chen_term2_mod32_per_prime_decompose {X D_p : ℝ} {z₀ p : ℕ} {w : ℕ → ℝ}
    (hX2 : 2 ≤ X) (hpP : p.Prime) (hp_gt : z₀ < p) (hz₀_ge2 : 2 ≤ z₀)
    (hw_abs : ∀ d : ℕ, |w d| ≤ 1)
    (hw_le_D : ∀ d : ℕ, D_p ≤ (d : ℝ) → w d = 0)
    (hw_moeb : ∀ m : ℕ, (if Nat.Coprime m (oddProd z₀) then (1 : ℝ) else 0) ≤
      ∑ d ∈ (Nat.gcd m (oddProd z₀)).divisors, w d) :
    (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
      q.Prime ∧ q % 32 = 5 ∧ p ∣ (q - 1) / 4 ∧
        Nat.Coprime ((q - 1) / 4) (oddProd z₀)).card : ℝ) ≤
    (TauCeti.Real.logIntegral X / (16 * ((p : ℝ) - 1))) *
        (∑ d ∈ (oddProd z₀).divisors, w d * (1 / (d.totient : ℝ))) +
      ∑ d ∈ (oddProd z₀).divisors.filter (fun d : ℕ ↦ (d : ℝ) < D_p),
        Nat.maxPrimeCountingLiModErrorInterval X (32 * p * d) := by
  have hp_odd : Odd p := hpP.odd_of_ne_two (by omega)
  let Sp := (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ q.Prime ∧ q % 32 = 5 ∧ p ∣ (q - 1) / 4
  have hcard_eq : (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
        q.Prime ∧ q % 32 = 5 ∧ p ∣ (q - 1) / 4 ∧
          Nat.Coprime ((q - 1) / 4) (oddProd z₀)).card : ℝ) =
      ∑ q ∈ Sp, if Nat.Coprime ((q - 1) / 4) (oddProd z₀) then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext q; simp only [Sp, Finset.mem_filter]; tauto
  have hswap : (∑ q ∈ Sp, ∑ d ∈ (Nat.gcd ((q - 1) / 4) (oddProd z₀)).divisors, w d) =
      ∑ d ∈ (oddProd z₀).divisors,
        w d * (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
          q.Prime ∧ q % 32 = 5 ∧ p * d ∣ (q - 1) / 4).card : ℝ) := by
    have h1 : ∀ q ∈ Sp,
        (∑ d ∈ (Nat.gcd ((q - 1) / 4) (oddProd z₀)).divisors, w d) =
          ∑ d ∈ (oddProd z₀).divisors, if d ∣ (q - 1) / 4 then w d else 0 := fun q _ ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨hd1, hd2⟩, _⟩; exact ⟨⟨hd2, (oddProd_pos z₀).ne'⟩, hd1⟩
      · rintro ⟨⟨hd2, _⟩, hd1⟩
        exact ⟨⟨hd1, hd2⟩, (Nat.gcd_pos_of_pos_right _ (oddProd_pos z₀)).ne'⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hp_cop_d : p.Coprime d := by
      have hd_dvd : d ∣ oddProd z₀ := Nat.dvd_of_mem_divisors hd
      refine hpP.coprime_iff_not_dvd.mpr fun hpd ↦ ?_
      have hp_mem : p ∈ (oddProd z₀).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpP, hpd.trans hd_dvd, (oddProd_pos z₀).ne'⟩
      have := (mem_primeFactors_oddProd.mp hp_mem).2.2
      omega
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    refine congrArg (fun s : Finset ℕ ↦ w d * (s.card : ℝ)) ?_
    ext q; simp only [Sp, Finset.mem_filter]
    exact ⟨fun ⟨⟨hI, hP, h32, hpd⟩, hdd⟩ ↦ ⟨hI, hP, h32, hp_cop_d.mul_dvd_of_dvd_of_dvd hpd hdd⟩,
           fun ⟨hI, hP, h32, hmul⟩ ↦ ⟨⟨hI, hP, h32, (dvd_mul_right p d).trans hmul⟩,
             (dvd_mul_left d p).trans hmul⟩⟩
  have hle_sieve : (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
        q.Prime ∧ q % 32 = 5 ∧ p ∣ (q - 1) / 4 ∧
          Nat.Coprime ((q - 1) / 4) (oddProd z₀)).card : ℝ) ≤
      ∑ d ∈ (oddProd z₀).divisors,
        w d * (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
          q.Prime ∧ q % 32 = 5 ∧ p * d ∣ (q - 1) / 4).card : ℝ) := by
    rw [hcard_eq, ← hswap]
    exact Finset.sum_le_sum fun q _ ↦ hw_moeb ((q - 1) / 4)
  have hper : ∀ d ∈ (oddProd z₀).divisors,
      w d * (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
        q.Prime ∧ q % 32 = 5 ∧ p * d ∣ (q - 1) / 4).card : ℝ) -
      w d * ((TauCeti.Real.logIntegral X / (16 * ((p : ℝ) - 1))) * (1 / (d.totient : ℝ))) ≤
      if (d : ℝ) < D_p then Nat.maxPrimeCountingLiModErrorInterval X (32 * p * d) else 0 := fun d hd ↦ by
    by_cases hdD : (d : ℝ) < D_p
    · simp only [hdD, ↓reduceIte]
      have hd_dvd : d ∣ oddProd z₀ := Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hd_odd : Odd d := odd_of_dvd_oddProd hd_dvd
      have hpd_odd : Odd (p * d) := hp_odd.mul hd_odd
      have hp_cop_d : p.Coprime d := by
        refine hpP.coprime_iff_not_dvd.mpr fun hpd ↦ ?_
        have hp_mem : p ∈ (oddProd z₀).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hpP, hpd.trans hd_dvd, (oddProd_pos z₀).ne'⟩
        have := (mem_primeFactors_oddProd.mp hp_mem).2.2
        omega
      obtain ⟨a, ha_cop, h32pd_tot, ha_iff⟩ := exists_crt_mod_32_mul_odd hpd_odd
      have hcnt : ((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
            q.Prime ∧ q % 32 = 5 ∧ p * d ∣ (q - 1) / 4).card =
          Nat.primeCountingMod X (32 * (p * d)) (a : ℤ) := by
        rw [← card_primes_mod_eq_primeCountingMod]
        congr 1; ext q; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hI, hP, h32, hdd⟩ ↦ ⟨hI, hP, (ha_iff q).mp ⟨h32, hdd⟩⟩,
               fun ⟨hI, hP, hm⟩ ↦ ⟨hI, hP, (ha_iff q).mpr hm⟩⟩
      rw [hcnt, ← mul_sub]
      have htot_eq : ((32 * (p * d)).totient : ℝ) = 16 * ((p : ℝ) - 1) * (d.totient : ℝ) := by
        rw [h32pd_tot, Nat.totient_mul hp_cop_d, Nat.totient_prime hpP]
        have hp1 : 1 ≤ p := hpP.one_le
        push_cast [Nat.cast_sub hp1]; ring
      have hrew : (TauCeti.Real.logIntegral X / (16 * ((p : ℝ) - 1))) * (1 / (d.totient : ℝ)) =
          TauCeti.Real.logIntegral X / ((32 * (p * d)).totient : ℝ) := by
        rw [htot_eq]
        have hp1_ne : ((p : ℝ) - 1) ≠ 0 := by
          have : (2 : ℝ) ≤ (p : ℝ) := Nat.ofNat_le_cast.mpr hpP.two_le; linarith
        have hdt_ne : (d.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hd_pos).ne'
        field_simp [hp1_ne, hdt_ne]
      rw [hrew]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, show 32 * (p * d) = 32 * p * d by ring]
      have hcopZ : IsCoprime (a : ℤ) ((32 * p * d : ℕ) : ℤ) :=
        Nat.isCoprime_iff_coprime.mpr (by simpa [mul_assoc] using ha_cop)
      have hq_pos : 0 < 32 * p * d := by have := hpP.pos; positivity
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw_abs d)).trans
        (Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModErrorInterval
          hX2 le_rfl hq_pos hcopZ)
    · simp only [hdD, ↓reduceIte, hw_le_D d (not_lt.mp hdD), zero_mul, sub_self, le_refl]
  have hdiff := Finset.sum_le_sum hper
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter] at hdiff
  have hmain_eq : ∑ d ∈ (oddProd z₀).divisors,
        w d * ((TauCeti.Real.logIntegral X / (16 * ((p : ℝ) - 1))) * (1 / (d.totient : ℝ))) =
      (TauCeti.Real.logIntegral X / (16 * ((p : ℝ) - 1))) *
        ∑ d ∈ (oddProd z₀).divisors, w d * (1 / (d.totient : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma chen_term2_mod32_rem_le {X D : ℝ} {z₀ y₀ Q : ℕ}
    (h32D_le_Q : 32 * D ≤ (Q : ℝ) + 1) :
    (∑ p ∈ (Finset.Ioc z₀ y₀).filter Nat.Prime,
      ∑ d ∈ (oddProd z₀).divisors.filter (fun d : ℕ ↦ (d : ℝ) < D / (p : ℝ)),
        Nat.maxPrimeCountingLiModErrorInterval X (32 * p * d)) ≤
    ∑ q ∈ Finset.Icc 1 Q, Nat.maxPrimeCountingLiModErrorInterval X q := by
  let Pairs := ((Finset.Ioc z₀ y₀).filter Nat.Prime).sigma fun p ↦
    (oddProd z₀).divisors.filter fun d : ℕ ↦ (d : ℝ) < D / (p : ℝ)
  have hsig : (∑ p ∈ (Finset.Ioc z₀ y₀).filter Nat.Prime,
        ∑ d ∈ (oddProd z₀).divisors.filter (fun d : ℕ ↦ (d : ℝ) < D / (p : ℝ)),
          Nat.maxPrimeCountingLiModErrorInterval X (32 * p * d)) =
      ∑ x ∈ Pairs, Nat.maxPrimeCountingLiModErrorInterval X (32 * x.1 * x.2) := by
    rw [Finset.sum_sigma]
  have hinj : Set.InjOn (fun x : (p : ℕ) × ℕ ↦ 32 * x.1 * x.2) (Pairs : Set ((p : ℕ) × ℕ)) := by
    intro x hx y hy heq
    rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hx) with ⟨hx1, hx2⟩
    rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hy) with ⟨hy1, hy2⟩
    have hxP : x.1.Prime := (Finset.mem_filter.mp hx1).2
    have hyP : y.1.Prime := (Finset.mem_filter.mp hy1).2
    have hx_gt : z₀ < x.1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hx1).1).1
    have hy_gt : z₀ < y.1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hy1).1).1
    have hx_dvd : x.2 ∣ oddProd z₀ := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hx2).1
    have hy_dvd : y.2 ∣ oddProd z₀ := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hy2).1
    have hmul : x.1 * x.2 = y.1 * y.2 :=
      Nat.mul_left_cancel (by decide : 0 < 32) (by dsimp at heq; linarith)
    have hx_eq : x.1 = y.1 := by
      have hdvd : x.1 ∣ y.1 * y.2 := hmul ▸ dvd_mul_right x.1 x.2
      rcases hxP.dvd_mul.mp hdvd with h1 | h2
      · exact ((Nat.dvd_prime hyP).mp h1).resolve_left hxP.ne_one
      · have hmem : x.1 ∈ (oddProd z₀).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hxP, h2.trans hy_dvd, (oddProd_pos z₀).ne'⟩
        have := (mem_primeFactors_oddProd.mp hmem).2.2
        omega
    have hx2_eq : x.2 = y.2 := Nat.mul_left_cancel hxP.pos (hx_eq ▸ hmul)
    rcases x with ⟨x1, x2⟩; rcases y with ⟨y1, y2⟩
    dsimp at hx_eq hx2_eq; subst hx_eq; subst hx2_eq; rfl
  have hsub : Pairs.image (fun x ↦ 32 * x.1 * x.2) ⊆ Finset.Icc 1 Q := fun q hq ↦ by
    rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
    rcases Finset.mem_sigma.mp hx with ⟨hx1, hx2⟩
    have hxP : x.1.Prime := (Finset.mem_filter.mp hx1).2
    have hx2_pos : 0 < x.2 := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hx2).1
    have hlt : (x.2 : ℝ) < D / (x.1 : ℝ) := (Finset.mem_filter.mp hx2).2
    have hprod_lt : (x.1 : ℝ) * (x.2 : ℝ) < D := by
      have h1 := (lt_div_iff₀ (Nat.cast_pos.mpr hxP.pos)).mp hlt
      linarith
    have h32_lt : (32 * x.1 * x.2 : ℕ) < Q + 1 := by
      have : ((32 * x.1 * x.2 : ℕ) : ℝ) < (Q : ℝ) + 1 := by push_cast; linarith
      exact_mod_cast this
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos (by decide) hxP.pos) hx2_pos, by omega⟩
  rw [hsig]
  calc ∑ x ∈ Pairs, Nat.maxPrimeCountingLiModErrorInterval X (32 * x.1 * x.2)
      = ∑ q ∈ Pairs.image (fun x ↦ 32 * x.1 * x.2), Nat.maxPrimeCountingLiModErrorInterval X q :=
        (Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)).symm
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, Nat.maxPrimeCountingLiModErrorInterval X q :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          Nat.maxPrimeCountingLiModErrorInterval_nonneg X _

private lemma chen_term2_mod32_per_prime_bound {X Y C_err δ : ℝ} {z₀ y₀ p : ℕ}
    (hCerr : 0 < C_err) (hδ : 0 < δ) (hδ_200 : δ ≤ 1 / 200)
    (hX_pos : 0 < X) (hX2 : 2 ≤ X) (hlogX : 64 ≤ Real.log X)
    (hY_pos : 0 < Y) (hY_le_X : Y ≤ X)
    (hz₀_ge3 : 3 ≤ z₀) (hy₀_eq : y₀ = ⌊Y ^ (1 / 3 : ℝ)⌋₊)
    (hlogz₀_le : Real.log (z₀ : ℝ) ≤ (1 / 8 : ℝ) * Real.log X)
    (hlogz₀_ge : (1 / 8 : ℝ) * Real.log X - 2 ≤ Real.log (z₀ : ℝ))
    (hV_ub : oddDensity z₀ ≤ (cOdd / Real.log (z₀ : ℝ)) * (1 + δ))
    (hbigD : (10 ^ 5 * C_err / δ) ^ (10 : ℝ) ≤ Real.log X)
    (h8_le : 8 ≤ δ * Real.log X)
    (hUpper : ∀ (b : ℕ) (D : ℝ), 2 ≤ b → 2 ≤ D → 1 ≤ Real.log D / Real.log (b : ℝ) →
      ∃ w : ℕ → ℝ,
        (∀ d : ℕ, |w d| ≤ 1) ∧
        (∀ d : ℕ, ¬ d ∣ oddProd b → w d = 0) ∧
        (∀ d : ℕ, D ≤ (d : ℝ) → w d = 0) ∧
        (∀ m : ℕ, (if Nat.Coprime m (oddProd b) then (1 : ℝ) else 0) ≤
          ∑ d ∈ (Nat.gcd m (oddProd b)).divisors, w d) ∧
        (∑ d ∈ (oddProd b).divisors, w d * (1 / (d.totient : ℝ))) ≤
          (Fbar (Real.log D / Real.log (b : ℝ)) +
            C_err * hPlus (Real.log D / Real.log (b : ℝ)) / (Real.log D) ^ (1 / 10 : ℝ)) *
            oddDensity b)
    (hp : p ∈ (Finset.Ioc z₀ y₀).filter Nat.Prime) :
    (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
      q.Prime ∧ q % 32 = 5 ∧ p ∣ (q - 1) / 4 ∧
        Nat.Coprime ((q - 1) / 4) (oddProd z₀)).card : ℝ) ≤
    (TauCeti.Real.logIntegral X / 16) * ((A_bar + 4 * δ) * (1 + δ) * (cOdd / Real.log X)) *
      ((1 : ℝ) / (((p : ℝ) - 1) * (1 / 2 - δ - Real.log (p : ℝ) / Real.log X))) +
    ∑ d ∈ (oddProd z₀).divisors.filter (fun d : ℕ ↦ (d : ℝ) < X ^ (1 / 2 - δ) / (p : ℝ)),
      Nat.maxPrimeCountingLiModErrorInterval X (32 * p * d) := by
  have hlogX_pos : 0 < Real.log X := by linarith
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := by linarith
  have hpP : p.Prime := (Finset.mem_filter.mp hp).2
  have hp_lo : z₀ < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
  have hp_hi : p ≤ y₀ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpP.pos
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hpP.two_le; linarith
  have hp_le_X13 : (p : ℝ) ≤ X ^ (1 / 3 : ℝ) := by
    calc (p : ℝ) ≤ (y₀ : ℝ) := Nat.cast_le.mpr hp_hi
      _ ≤ Y ^ (1 / 3 : ℝ) := by rw [hy₀_eq]; exact Nat.floor_le (by positivity)
      _ ≤ X ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hY_pos.le hY_le_X (by norm_num)
  have hlogp_le : Real.log (p : ℝ) ≤ (1 / 3 : ℝ) * Real.log X := by
    have := Real.log_le_log hp_pos hp_le_X13
    rwa [Real.log_rpow hX_pos] at this
  have hlogp_gt : Real.log (z₀ : ℝ) < Real.log (p : ℝ) :=
    Real.log_lt_log (by positivity) (by exact_mod_cast hp_lo)
  set D_p : ℝ := X ^ (1 / 2 - δ) / (p : ℝ)
  have hDp_pos : 0 < D_p := by positivity
  have hlogDp : Real.log D_p = (1 / 2 - δ) * Real.log X - Real.log (p : ℝ) := by
    dsimp only [D_p]; rw [Real.log_div (by positivity) hp_pos.ne', Real.log_rpow hX_pos]
  have hlogDp_ge : (1 / 7 : ℝ) * Real.log X ≤ Real.log D_p := by
    rw [hlogDp]; nlinarith only [hδ_200, hlogX_pos, hlogp_le]
  have hDp_ge2 : 2 ≤ D_p := by
    have : Real.exp 1 ≤ D_p := by
      rw [← Real.exp_log hDp_pos]; exact Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_one_gt_two]
  set s_p : ℝ := Real.log D_p / Real.log (z₀ : ℝ)
  have hsp_ge1 : 1 ≤ s_p := by
    dsimp only [s_p]; rw [le_div_iff₀ hlogz₀_pos]; linarith
  have hsp_le3 : s_p ≤ 3 := by
    dsimp only [s_p]; rw [div_le_iff₀ hlogz₀_pos]
    have h4z : (1 / 2 - δ) * Real.log X ≤ 4 * Real.log (z₀ : ℝ) := by linarith
    rw [hlogDp]; linarith
  obtain ⟨w, hw_abs, _, hw_le_Dp, hw_moeb, hw_sum⟩ := hUpper z₀ D_p (by omega) hDp_ge2 hsp_ge1
  have hdec := chen_term2_mod32_per_prime_decompose hX2 hpP hp_lo (by omega) hw_abs hw_le_Dp hw_moeb
  have hFbar_sp : Fbar s_p = A_bar / s_p := Fbar_eq_A_bar_div hsp_le3
  have hhPlus_sp : hPlus s_p ≤ 4 := by
    have hm := hPlus_antitone (a := 1) (b := s_p) (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr hsp_ge1) hsp_ge1
    have h1 : hPlus 1 ≤ 4 := by
      unfold hPlus; simp only [show (1 : ℝ) < 3 by norm_num, ↓reduceIte]
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    linarith
  have hlogDp10 : C_err * hPlus s_p / (Real.log D_p) ^ (1 / 10 : ℝ) ≤ δ := by
    have hpow : (10 ^ 5 * C_err / δ) / 7 ≤ (Real.log D_p) ^ (1 / 10 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hbigD (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_mul (by positivity), show (10 : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] at h1
      have h2 := Real.rpow_le_rpow (by positivity) hlogDp_ge (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [Real.mul_rpow (by norm_num) hlogX_pos.le] at h2
      have h17 : (1 / 7 : ℝ) ≤ (1 / 7 : ℝ) ^ (1 / 10 : ℝ) := by
        have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 7) (by norm_num) (by norm_num : (1 / 10 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at h
      have h3 := mul_le_mul_of_nonneg_right h17 (Real.rpow_nonneg hlogX_pos.le (1 / 10 : ℝ))
      have h4 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 7)
      linarith
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
    have h1 : 4 * C_err ≤ δ * ((10 ^ 5 * C_err / δ) / 7) := by field_simp [hδ.ne']; linarith
    have h2 : C_err * hPlus s_p ≤ 4 * C_err := by nlinarith only [hCerr, hhPlus_sp]
    nlinarith only [h1, h2, hpow, hδ]
  have hs_val : (Fbar s_p + C_err * hPlus s_p / (Real.log D_p) ^ (1 / 10 : ℝ)) * oddDensity z₀ ≤
      ((A_bar + 4 * δ) * (1 + δ) * (cOdd / Real.log X)) *
        (1 / (1 / 2 - δ - Real.log (p : ℝ) / Real.log X)) := by
    have hden_pos : 0 < 1 / 2 - δ - Real.log (p : ℝ) / Real.log X := by
      have : Real.log (p : ℝ) / Real.log X ≤ 1 / 3 := (div_le_iff₀ hlogX_pos).mpr (by linarith)
      linarith
    have hlogDp_eq : Real.log D_p = (1 / 2 - δ - Real.log (p : ℝ) / Real.log X) * Real.log X := by
      rw [hlogDp]; field_simp [hlogX_pos.ne']
    have hmain_id : (A_bar / s_p) * (cOdd / Real.log (z₀ : ℝ)) =
        A_bar * (cOdd / Real.log X) * (1 / (1 / 2 - δ - Real.log (p : ℝ) / Real.log X)) := by
      dsimp only [s_p]; rw [hlogDp_eq]
      field_simp [hlogz₀_pos.ne', hlogX_pos.ne', hden_pos.ne']
    have herr_id : δ * (cOdd / Real.log (z₀ : ℝ)) ≤
        4 * δ * (cOdd / Real.log X) * (1 / (1 / 2 - δ - Real.log (p : ℝ) / Real.log X)) := by
      have hden_le : 1 / 2 - δ - Real.log (p : ℝ) / Real.log X ≤ 1 / 2 := by
        have : 0 ≤ Real.log (p : ℝ) / Real.log X := by
          have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpP.one_le)
          positivity
        linarith
      have h1 : (1 / 2 - δ - Real.log (p : ℝ) / Real.log X) * Real.log X ≤ 4 * Real.log (z₀ : ℝ) := by
        have hlp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hpP.one_le)
        have hrew' : (1 / 2 - δ - Real.log (p : ℝ) / Real.log X) * Real.log X =
            (1 / 2 - δ) * Real.log X - Real.log (p : ℝ) := by field_simp [hlogX_pos.ne']
        rw [hrew']; linarith
      rw [show 4 * δ * (cOdd / Real.log X) * (1 / (1 / 2 - δ - Real.log (p : ℝ) / Real.log X)) =
        δ * cOdd * (4 / ((1 / 2 - δ - Real.log (p : ℝ) / Real.log X) * Real.log X)) by
          field_simp [hlogX_pos.ne', hden_pos.ne'],
        show δ * (cOdd / Real.log (z₀ : ℝ)) = δ * cOdd * (1 / Real.log (z₀ : ℝ)) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hδ.le cOdd_pos.le)
      rw [div_le_div_iff₀ hlogz₀_pos (mul_pos hden_pos hlogX_pos)]
      linarith
    have hA_pos : 0 < A_bar := by unfold A_bar; norm_num
    have hstep1 : (Fbar s_p + C_err * hPlus s_p / (Real.log D_p) ^ (1 / 10 : ℝ)) * oddDensity z₀ ≤
        (A_bar / s_p + δ) * ((cOdd / Real.log (z₀ : ℝ)) * (1 + δ)) := by
      rw [hFbar_sp]
      exact mul_le_mul (add_le_add le_rfl hlogDp10) hV_ub (oddDensity_pos z₀).le (by positivity)
    have hstep2 : (A_bar / s_p + δ) * (cOdd / Real.log (z₀ : ℝ)) ≤
        (A_bar + 4 * δ) * (cOdd / Real.log X) * (1 / (1 / 2 - δ - Real.log (p : ℝ) / Real.log X)) := by
      rw [add_mul, hmain_id]; linarith
    have hstep3 := mul_le_mul_of_nonneg_right hstep2 (show 0 ≤ 1 + δ by linarith)
    linarith [hstep1, hstep3,
      show (A_bar / s_p + δ) * ((cOdd / Real.log (z₀ : ℝ)) * (1 + δ)) =
        ((A_bar / s_p + δ) * (cOdd / Real.log (z₀ : ℝ))) * (1 + δ) by ring,
      show ((A_bar + 4 * δ) * (cOdd / Real.log X) * (1 / (1 / 2 - δ - Real.log (p : ℝ) / Real.log X))) * (1 + δ) =
        ((A_bar + 4 * δ) * (1 + δ) * (cOdd / Real.log X)) * (1 / (1 / 2 - δ - Real.log (p : ℝ) / Real.log X)) by ring]
  have hli_nn : 0 ≤ TauCeti.Real.logIntegral X / (16 * ((p : ℝ) - 1)) :=
    div_nonneg (TauCeti.Real.logIntegral_nonneg hX2) (by positivity)
  have hcomb := mul_le_mul_of_nonneg_left (hw_sum.trans hs_val) hli_nn
  have hrew : (TauCeti.Real.logIntegral X / (16 * ((p : ℝ) - 1))) *
        (((A_bar + 4 * δ) * (1 + δ) * (cOdd / Real.log X)) *
          (1 / (1 / 2 - δ - Real.log (p : ℝ) / Real.log X))) =
      (TauCeti.Real.logIntegral X / 16) * ((A_bar + 4 * δ) * (1 + δ) * (cOdd / Real.log X)) *
        ((1 : ℝ) / (((p : ℝ) - 1) * (1 / 2 - δ - Real.log (p : ℝ) / Real.log X))) := by
    have hden_ne : 1 / 2 - δ - Real.log (p : ℝ) / Real.log X ≠ 0 := by
      have : Real.log (p : ℝ) / Real.log X ≤ 1 / 3 := (div_le_iff₀ hlogX_pos).mpr (by linarith)
      linarith
    field_simp [hp1_pos.ne', hden_ne, hlogX_pos.ne']
  rw [hrew] at hcomb
  linarith

/-- **Term 2 Upper Bound (`q ≡ 5 (mod 32)`)**: with `Y = (X + 1) / 2`, `z₀ = ⌊Y ^ (1 / 8)⌋₊`,
`y₀ = ⌊Y ^ (1 / 3)⌋₊`, eventually `|Term 2| ≤ (2 * A_bar * log 6 + ε) * (cOdd / 16) * X / (log X)^2`. -/
lemma chen_term2_upper_mod32 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop,
      let z₀ := ⌊((X + 1) / 2) ^ (1 / 8 : ℝ)⌋₊
      let y₀ := ⌊((X + 1) / 2) ^ (1 / 3 : ℝ)⌋₊
      (∑ p ∈ (Finset.Ioc z₀ y₀).filter Nat.Prime,
        (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
          q.Prime ∧ q % 32 = 5 ∧ p ∣ (q - 1) / 4 ∧
            Nat.Coprime ((q - 1) / 4) (oddProd z₀)).card : ℝ)) ≤
        (2 * A_bar * Real.log 6 + ε) * (cOdd / 16) * X / (Real.log X) ^ 2 := by
  obtain ⟨C_err, hCerr, hUpper⟩ := exists_linear_sieve_upper
  obtain ⟨C_M, hCM, hMert⟩ := exists_oddDensity_mertens
  obtain ⟨C_mert, hCm, hMertP⟩ := exists_sum_Ioc_inv_pred_prime_mertens
  have hc := cOdd_pos
  have hA_pos : 0 < A_bar := by unfold A_bar; norm_num
  set δ : ℝ := min (1 / 200 : ℝ) (ε / (1000 * A_bar + 1000))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_200 : δ ≤ 1 / 200 := min_le_left _ _
  have hδ_eps : δ ≤ ε / (1000 * A_bar + 1000) := min_le_right _ _
  obtain ⟨C_bv, hCbv, hBV⟩ :=
    (Nat.elliottHalberstamAt_of_lt_half (ϑ := 1 / 2 - δ / 2) (by linarith)).sum_le_of_le_div_rpow_log
      (A := 3) (B := 0) (by norm_num) le_rfl
  have hli := TauCeti.Real.tendsto_logIntegral_mul_log_div_atTop
  have hY_tendsto : Tendsto (fun X : ℝ ↦ (X + 1) / 2) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num)
  filter_upwards [
    hli.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + δ)),
    eventually_ge_atTop (Real.exp (max 64 (max (10 ^ 6 * (C_M + C_bv + 1) / (cOdd * δ))
      ((10 ^ 5 * C_err / δ) ^ (10 : ℝ))))),
    eventually_ge_atTop ((64 : ℝ) ^ (2 / δ)),
    hY_tendsto.eventually (chen_term2_prime_sum_upper hCm hδ (by linarith) hMertP)] with
      X hliX hXexp hX64 hpsumY
  intro z₀ y₀
  have hlogX_max : max 64 (max (10 ^ 6 * (C_M + C_bv + 1) / (cOdd * δ))
      ((10 ^ 5 * C_err / δ) ^ (10 : ℝ))) ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hXexp
  have hlogX : 64 ≤ Real.log X := (le_max_left _ _).trans hlogX_max
  have hlogX_pos : 0 < Real.log X := by linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXexp
  have hX2 : 2 ≤ X := by
    have : Real.exp 1 ≤ X := (Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ 64)).trans
      ((Real.exp_le_exp.mpr (le_max_left _ _)).trans hXexp)
    linarith [Real.exp_one_gt_two]
  set Y : ℝ := (X + 1) / 2
  have hY_pos : 0 < Y := by dsimp [Y]; linarith
  have hY_le_X : Y ≤ X := by dsimp [Y]; linarith
  have hY_ge_half : X / 2 ≤ Y := by dsimp [Y]; linarith
  have hlogY_le : Real.log Y ≤ Real.log X := Real.log_le_log hY_pos hY_le_X
  have hlogY_ge : Real.log X - 1 ≤ Real.log Y := by
    have h1 := Real.log_le_log (by positivity) hY_ge_half
    rw [Real.log_div hX_pos.ne' two_ne_zero] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hlogY_pos : 0 < Real.log Y := by linarith
  have hz₀_ge3 : 3 ≤ z₀ := Nat.le_floor <| by
    have h1 : Real.exp 7 ≤ Y ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hY_pos]; exact Real.exp_le_exp.mpr (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 7 := by
      have h22 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
      rw [← Real.exp_nat_mul] at h22; norm_num at h22
      linarith [Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 7)]
    push_cast; exact h3.trans h1
  have hz₀_le : (z₀ : ℝ) ≤ X ^ (1 / 8 : ℝ) :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow hY_pos.le hY_le_X (by norm_num))
  have hz₀_r : Y ^ (1 / 8 : ℝ) / 2 ≤ (z₀ : ℝ) := by
    have h2 : (2 : ℝ) ≤ Y ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hY_pos]
      linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log Y * (1 / 8))]
    linarith [Nat.lt_floor_add_one (Y ^ (1 / 8 : ℝ))]
  have hlogz₀_le : Real.log (z₀ : ℝ) ≤ (1 / 8 : ℝ) * Real.log X := by
    have h := Real.log_le_log (by positivity) hz₀_le
    rwa [Real.log_rpow hX_pos] at h
  have hlogz₀_ge : (1 / 8 : ℝ) * Real.log X - 2 ≤ Real.log (z₀ : ℝ) := by
    have h := Real.log_le_log (by positivity) hz₀_r
    rw [Real.log_div (by positivity) two_ne_zero, Real.log_rpow hY_pos] at h
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := by linarith
  have hbig : 10 ^ 6 * (C_M + C_bv + 1) / (cOdd * δ) ≤ Real.log X :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hlogX_max)
  have hbig' := (div_le_iff₀ (mul_pos hc hδ)).mp hbig
  have hbigD : (10 ^ 5 * C_err / δ) ^ (10 : ℝ) ≤ Real.log X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hlogX_max)
  have hV_ub : oddDensity z₀ ≤ (cOdd / Real.log (z₀ : ℝ)) * (1 + δ) := by
    have h1 : oddDensity z₀ - cOdd / Real.log (z₀ : ℝ) ≤ C_M / (Real.log (z₀ : ℝ)) ^ 2 := by
      have h := (abs_le.mp (hMert (z₀ : ℝ) (by exact_mod_cast hz₀_ge3))).2
      rwa [Nat.floor_natCast] at h
    have h2 : C_M / (Real.log (z₀ : ℝ)) ^ 2 ≤ δ * (cOdd / Real.log (z₀ : ℝ)) := by
      have hlogz_big : (1 / 12 : ℝ) * Real.log X ≤ Real.log (z₀ : ℝ) := by linarith
      rw [show δ * (cOdd / Real.log (z₀ : ℝ)) = (δ * cOdd * Real.log (z₀ : ℝ)) / (Real.log (z₀ : ℝ)) ^ 2 by
        field_simp [hlogz₀_pos.ne']]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have h3 := mul_le_mul_of_nonneg_right hlogz_big (mul_pos hc hδ).le
      linarith only [hbig', h3, hCM, hCbv]
    linarith
  -- Compare `1/(1/2 - δ - log p / log X) ≤ 1/(1/2 - δ - log p / log Y)` since `log Y ≤ log X`:
  have hpsum : ∑ p ∈ (Finset.Ioc z₀ y₀).filter Nat.Prime,
        (1 : ℝ) / (((p : ℝ) - 1) * (1 / 2 - δ - Real.log (p : ℝ) / Real.log X)) ≤
      (1 + 32 * δ) * (2 * Real.log 6) + δ := by
    refine (Finset.sum_le_sum fun p hp ↦ ?_).trans hpsumY
    have hpP : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_hi : p ≤ y₀ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpP.pos
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hpP.two_le; linarith
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpP.one_le)
    have hlogp_le_Y : Real.log (p : ℝ) ≤ (1 / 3 : ℝ) * Real.log Y := by
      have h1 : (p : ℝ) ≤ Y ^ (1 / 3 : ℝ) := (Nat.cast_le.mpr hp_hi).trans (Nat.floor_le (by positivity))
      have := Real.log_le_log hp_pos h1
      rwa [Real.log_rpow hY_pos] at this
    have hdenY_pos : 0 < 1 / 2 - δ - Real.log (p : ℝ) / Real.log Y := by
      have : Real.log (p : ℝ) / Real.log Y ≤ 1 / 3 := (div_le_iff₀ hlogY_pos).mpr (by linarith)
      linarith
    have hrat_le : Real.log (p : ℝ) / Real.log X ≤ Real.log (p : ℝ) / Real.log Y :=
      div_le_div_of_nonneg_left hlogp_nn hlogY_pos hlogY_le
    refine one_div_le_one_div_of_le (mul_pos hp1_pos hdenY_pos) ?_
    exact mul_le_mul_of_nonneg_left (by linarith) hp1_pos.le
  have h8_le : 8 ≤ δ * Real.log X := by
    have h1 := Real.log_le_log (by positivity) hX64
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 64)] at h1
    have hlog64 : (4 : ℝ) ≤ Real.log 64 := by
      have he4 : Real.exp 4 ≤ (64 : ℝ) := by
        have he1 : Real.exp 1 ≤ (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
        have h4 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
        rw [← Real.exp_nat_mul] at h4; norm_num at h4; linarith
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 4) he4
    have h2 : (2 / δ) * 4 ≤ (2 / δ) * Real.log 64 := mul_le_mul_of_nonneg_left hlog64 (by positivity)
    have h3 : 8 / δ ≤ Real.log X := by linarith [show (2 / δ) * 4 = 8 / δ by ring]
    linarith [(div_le_iff₀ hδ).mp h3]
  -- Sum per-prime bounds:
  have hsum_all := Finset.sum_le_sum fun p hp ↦
    chen_term2_mod32_per_prime_bound hCerr hδ hδ_200 hX_pos hX2 hlogX hY_pos hY_le_X
      hz₀_ge3 rfl hlogz₀_le hlogz₀_ge hV_ub hbigD h8_le hUpper hp
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_all
  set D : ℝ := X ^ (1 / 2 - δ)
  set Q : ℕ := ⌊X ^ (1 / 2 - δ / 2)⌋₊
  have h32D_le_Q : 32 * D ≤ (Q : ℝ) + 1 := by
    have h32 : (32 : ℝ) ≤ X ^ (δ / 2) := by
      have h64 := Real.rpow_le_rpow (by positivity) hX64 (by positivity : 0 ≤ δ / 2)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64),
        show (2 / δ) * (δ / 2) = 1 by field_simp [hδ.ne'], Real.rpow_one] at h64
      linarith
    have h1 := mul_le_mul_of_nonneg_right h32 (Real.rpow_nonneg hX_pos.le (1 / 2 - δ))
    rw [← Real.rpow_add hX_pos, show δ / 2 + (1 / 2 - δ) = 1 / 2 - δ / 2 by ring] at h1
    linarith [Nat.lt_floor_add_one (X ^ (1 / 2 - δ / 2))]
  have hrem_le := chen_term2_mod32_rem_le (X := X) (D := D) (z₀ := z₀) (y₀ := y₀) (Q := Q) h32D_le_Q
  have hli_ub : TauCeti.Real.logIntegral X ≤ (1 + δ) * X / Real.log X := by
    have h1 := (div_lt_iff₀ hX_pos).mp hliX
    rw [le_div_iff₀ hlogX_pos]; linarith
  have hmain_ub : (TauCeti.Real.logIntegral X / 16) * ((A_bar + 4 * δ) * (1 + δ) * (cOdd / Real.log X)) *
        (∑ p ∈ (Finset.Ioc z₀ y₀).filter Nat.Prime,
          (1 : ℝ) / (((p : ℝ) - 1) * (1 / 2 - δ - Real.log (p : ℝ) / Real.log X))) ≤
      (2 * A_bar * Real.log 6 + ε / 2) * (cOdd / 16) * X / (Real.log X) ^ 2 := by
    have hli_div : TauCeti.Real.logIntegral X / 16 ≤ ((1 + δ) * X / Real.log X) / 16 :=
      div_le_div_of_nonneg_right hli_ub (by norm_num)
    have hli_nn : 0 ≤ TauCeti.Real.logIntegral X / 16 :=
      div_nonneg (TauCeti.Real.logIntegral_nonneg hX2) (by norm_num)
    have hprod1 : (TauCeti.Real.logIntegral X / 16) * ((A_bar + 4 * δ) * (1 + δ) * (cOdd / Real.log X)) ≤
        (((1 + δ) * X / Real.log X) / 16) * ((A_bar + 4 * δ) * (1 + δ) * (cOdd / Real.log X)) :=
      mul_le_mul_of_nonneg_right hli_div (by positivity)
    have hprod2 := mul_le_mul hprod1 hpsum
      (Finset.sum_nonneg fun p hp ↦ by
        have hpP : p.Prime := (Finset.mem_filter.mp hp).2
        have hp_hi : p ≤ y₀ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2
        have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpP.pos
        have hp_le_X13 : (p : ℝ) ≤ X ^ (1 / 3 : ℝ) :=
          (Nat.cast_le.mpr hp_hi).trans ((Nat.floor_le (by positivity)).trans
            (Real.rpow_le_rpow hY_pos.le hY_le_X (by norm_num)))
        have hlp : Real.log (p : ℝ) ≤ (1 / 3 : ℝ) * Real.log X := by
          have := Real.log_le_log hp_pos hp_le_X13; rwa [Real.log_rpow hX_pos] at this
        have hden : 0 < 1 / 2 - δ - Real.log (p : ℝ) / Real.log X := by
          have : Real.log (p : ℝ) / Real.log X ≤ 1 / 3 := (div_le_iff₀ hlogX_pos).mpr (by linarith)
          linarith
        have hp1 : 0 < (p : ℝ) - 1 := by
          have : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hpP.two_le; linarith
        positivity)
      (by positivity)
    have hrew : (((1 + δ) * X / Real.log X) / 16) * ((A_bar + 4 * δ) * (1 + δ) * (cOdd / Real.log X)) *
          ((1 + 32 * δ) * (2 * Real.log 6) + δ) =
        ((1 + δ) ^ 2 * (A_bar + 4 * δ) * ((1 + 32 * δ) * (2 * Real.log 6) + δ)) *
          ((cOdd / 16) * X / (Real.log X) ^ 2) := by ring
    have hcoef : (1 + δ) ^ 2 * (A_bar + 4 * δ) * ((1 + 32 * δ) * (2 * Real.log 6) + δ) ≤
        2 * A_bar * Real.log 6 + ε / 2 := by
      have hlog6_le : Real.log 6 ≤ 2 := by linarith [log_six_le]
      have hlog6_nn : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
      have hde : (1000 * A_bar + 1000) * δ ≤ ε := by
        have := (le_div_iff₀ (by positivity : 0 < 1000 * A_bar + 1000)).mp hδ_eps
        linarith
      have h1 : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith only [hδ, hδ_200]
      have h2 : (1 + 3 * δ) * (A_bar + 4 * δ) ≤ A_bar + (3 * A_bar + 5) * δ := by
        nlinarith only [hδ, hδ_200, hA_pos]
      have h3 : (1 + δ) ^ 2 * (A_bar + 4 * δ) ≤ A_bar + (3 * A_bar + 5) * δ :=
        (mul_le_mul_of_nonneg_right h1 (by positivity)).trans h2
      have h4 : (A_bar + (3 * A_bar + 5) * δ) * ((1 + 32 * δ) * (2 * Real.log 6) + δ) ≤
          2 * A_bar * Real.log 6 + (400 * A_bar + 200) * δ := by
        have h32 : (1 + 32 * δ) * (2 * Real.log 6) + δ ≤ 2 * Real.log 6 + 130 * δ := by
          nlinarith only [hδ, hδ_200, hlog6_le, hlog6_nn]
        have hstep := mul_le_mul_of_nonneg_left h32 (by positivity : 0 ≤ A_bar + (3 * A_bar + 5) * δ)
        have h6 : (A_bar + (3 * A_bar + 5) * δ) * (2 * Real.log 6 + 130 * δ) ≤
            2 * A_bar * Real.log 6 + (400 * A_bar + 200) * δ := by
          have hd2 : δ ^ 2 ≤ δ := by nlinarith only [hδ, hδ_200]
          have hAd2 : A_bar * δ ^ 2 ≤ A_bar * δ := by nlinarith only [hd2, hA_pos]
          nlinarith only [hδ, hδ_200, hA_pos, hlog6_le, hlog6_nn, hd2, hAd2]
        exact hstep.trans h6
      have h5 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (1 + 32 * δ) * (2 * Real.log 6) + δ by positivity)
      linarith
    rw [hrew] at hprod2
    have hmul := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ (cOdd / 16) * X / (Real.log X) ^ 2 by positivity)
    linarith [show (2 * A_bar * Real.log 6 + ε / 2) * ((cOdd / 16) * X / (Real.log X) ^ 2) =
      (2 * A_bar * Real.log 6 + ε / 2) * (cOdd / 16) * X / (Real.log X) ^ 2 by ring]
  have hbv_ub : ∑ q ∈ Finset.Icc 1 Q, Nat.maxPrimeCountingLiModErrorInterval X q ≤
      (ε / 2) * (cOdd / 16) * X / (Real.log X) ^ 2 :=
    bv_sum_le_eps_div16 hX_pos hX2 hlogX_pos hCbv hCM hε hδ
      (by
        have := (le_div_iff₀ (by positivity : 0 < 1000 * A_bar + 1000)).mp hδ_eps
        nlinarith only [this, hA_pos, hδ])
      hbig (Nat.floor_le (by positivity)) hBV
  linarith [hsum_all, hmain_ub, hrem_le, hbv_ub,
    show (2 * A_bar * Real.log 6 + ε / 2) * (cOdd / 16) * X / (Real.log X) ^ 2 +
      (ε / 2) * (cOdd / 16) * X / (Real.log X) ^ 2 =
      (2 * A_bar * Real.log 6 + ε) * (cOdd / 16) * X / (Real.log X) ^ 2 by ring]

/-! ### 4. Term 3 Switching Upper Bound for `n ≡ 1 (mod 8)` (`4 * n + 1` prime) -/

private lemma chen_term3_mod32_decompose {z₀ y₀ N R Q : ℕ} {D : ℝ} {w : ℕ → ℝ}
    (hw_abs : ∀ d : ℕ, |w d| ≤ 1)
    (hw_le_D : ∀ d : ℕ, D ≤ (d : ℝ) → w d = 0)
    (hw_moeb : ∀ m : ℕ, (if Nat.Coprime m (oddProd R) then (1 : ℝ) else 0) ≤
      ∑ d ∈ (Nat.gcd m (oddProd R)).divisors, w d)
    (h8D_le_Q : 8 * D ≤ (Q : ℝ) + 1) :
    (((chenTripleSet z₀ y₀ N).filter fun n ↦ n % 8 = 1 ∧ (4 * n + 1).Prime).card : ℝ) ≤
      (((chenTripleSet z₀ y₀ N).card : ℝ) / 4) *
        (∑ d ∈ (oddProd R).divisors, w d * (1 / (d.totient : ℝ))) +
      (R : ℝ) + ∑ q ∈ Finset.Icc 1 Q, chenTripleDiscrepancy z₀ y₀ N q := by
  let Target := (chenTripleSet z₀ y₀ N).filter fun n ↦ n % 8 = 1 ∧ (4 * n + 1).Prime
  let Small := Target.filter fun n ↦ 4 * n + 1 ≤ R
  let Big := Target.filter fun n ↦ R < 4 * n + 1
  have hpart : (Target.card : ℝ) = (Small.card : ℝ) + (Big.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := Target) (p := fun n ↦ 4 * n + 1 ≤ R)
    have hBig_eq : Target.filter (fun n ↦ ¬ 4 * n + 1 ≤ R) = Big := by
      ext n; simp only [Big, Finset.mem_filter, not_le]
    rw [hBig_eq] at h; exact_mod_cast h.symm
  have hSmall_le : (Small.card : ℝ) ≤ (R : ℝ) := by
    have hsub : Small ⊆ Finset.Icc 1 R := fun n hn ↦ by
      have hnT := (Finset.mem_filter.mp hn).1
      have hnC := (Finset.mem_filter.mp hnT).1
      have hn_pos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hnC).1).1
      have hnR := (Finset.mem_filter.mp hn).2
      exact Finset.mem_Icc.mpr ⟨hn_pos, by omega⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  have hBig_le : (Big.card : ℝ) ≤
      ∑ d ∈ (oddProd R).divisors,
        w d * (((chenTripleSet z₀ y₀ N).filter fun n ↦ n % 8 = 1 ∧ d ∣ 4 * n + 1).card : ℝ) := by
    have hpt : ∀ n ∈ (chenTripleSet z₀ y₀ N).filter (fun n ↦ n % 8 = 1),
        (if R < 4 * n + 1 ∧ (4 * n + 1).Prime then (1 : ℝ) else 0) ≤
          ∑ d ∈ (Nat.gcd (4 * n + 1) (oddProd R)).divisors, w d := fun n _ ↦ by
      split_ifs with h
      · have hcop : Nat.Coprime (4 * n + 1) (oddProd R) := by
          refine h.2.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
          have hmem : 4 * n + 1 ∈ (oddProd R).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨h.2, hdvd, (oddProd_pos R).ne'⟩
          have := (mem_primeFactors_oddProd.mp hmem).2.2
          omega
        have h1 := hw_moeb (4 * n + 1)
        rwa [ite_eq_left hcop] at h1
      · have h0 : (0 : ℝ) ≤ if Nat.Coprime (4 * n + 1) (oddProd R) then 1 else 0 := by
          split_ifs <;> norm_num
        exact h0.trans (hw_moeb (4 * n + 1))
    have hBig_sum : (Big.card : ℝ) =
        ∑ n ∈ (chenTripleSet z₀ y₀ N).filter (fun n ↦ n % 8 = 1),
          if R < 4 * n + 1 ∧ (4 * n + 1).Prime then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2; ext n; simp only [Big, Target, Finset.mem_filter]; tauto
    have hswap : (∑ n ∈ (chenTripleSet z₀ y₀ N).filter (fun n ↦ n % 8 = 1),
          ∑ d ∈ (Nat.gcd (4 * n + 1) (oddProd R)).divisors, w d) =
        ∑ d ∈ (oddProd R).divisors,
          w d * (((chenTripleSet z₀ y₀ N).filter fun n ↦ n % 8 = 1 ∧ d ∣ 4 * n + 1).card : ℝ) := by
      have h1 : ∀ n ∈ (chenTripleSet z₀ y₀ N).filter (fun n ↦ n % 8 = 1),
          (∑ d ∈ (Nat.gcd (4 * n + 1) (oddProd R)).divisors, w d) =
            ∑ d ∈ (oddProd R).divisors, if d ∣ 4 * n + 1 then w d else 0 := fun n _ ↦ by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨hd1, hd2⟩, _⟩; exact ⟨⟨hd2, (oddProd_pos R).ne'⟩, hd1⟩
        · rintro ⟨⟨hd2, _⟩, hd1⟩
          exact ⟨⟨hd1, hd2⟩, (Nat.gcd_pos_of_pos_right _ (oddProd_pos R)).ne'⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      refine congrArg (fun s : Finset ℕ ↦ w d * (s.card : ℝ)) ?_
      ext n; simp only [Finset.mem_filter]; tauto
    rw [hBig_sum, ← hswap]
    exact Finset.sum_le_sum hpt
  have hsieve_split :
      (∑ d ∈ (oddProd R).divisors,
        w d * (((chenTripleSet z₀ y₀ N).filter fun n ↦ n % 8 = 1 ∧ d ∣ 4 * n + 1).card : ℝ)) ≤
      (((chenTripleSet z₀ y₀ N).card : ℝ) / 4) *
        (∑ d ∈ (oddProd R).divisors, w d * (1 / (d.totient : ℝ))) +
      ∑ q ∈ Finset.Icc 1 Q, chenTripleDiscrepancy z₀ y₀ N q := by
    have hper : ∀ d ∈ (oddProd R).divisors,
        w d * (((chenTripleSet z₀ y₀ N).filter fun n ↦ n % 8 = 1 ∧ d ∣ 4 * n + 1).card : ℝ) -
        w d * ((((chenTripleSet z₀ y₀ N).card : ℝ) / 4) * (1 / (d.totient : ℝ))) ≤
        if (d : ℝ) < D then chenTripleDiscrepancy z₀ y₀ N (8 * d) else 0 := fun d hd ↦ by
      by_cases hdD : (d : ℝ) < D
      · simp only [hdD, ↓reduceIte]
        have hd_dvd : d ∣ oddProd R := Nat.dvd_of_mem_divisors hd
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        obtain ⟨a, ha_cop, h8d_tot, ha_iff⟩ := exists_crt_mod_8_mul_odd (odd_of_dvd_oddProd hd_dvd)
        have hcnt_eq : ((chenTripleSet z₀ y₀ N).filter fun n ↦ n % 8 = 1 ∧ d ∣ 4 * n + 1).card =
            chenTripleModCount z₀ y₀ N (8 * d) a := by
          dsimp only [chenTripleModCount]; congr 1; ext n; simp only [Finset.mem_filter, ha_iff]
        rw [hcnt_eq, ← mul_sub]
        have hrew : (((chenTripleSet z₀ y₀ N).card : ℝ) / 4) * (1 / (d.totient : ℝ)) =
            ((chenTripleSet z₀ y₀ N).card : ℝ) / ((8 * d).totient : ℝ) := by
          rw [h8d_tot]; push_cast; ring
        rw [hrew]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hw_abs d)).trans
          (abs_chenTripleModCount_sub_le_discrepancy (by omega) ha_cop)
      · simp only [hdD, ↓reduceIte, hw_le_D d (not_lt.mp hdD), zero_mul, sub_self, le_refl]
    have hdiff_le := Finset.sum_le_sum hper
    rw [Finset.sum_sub_distrib] at hdiff_le
    have hmain_eq : ∑ d ∈ (oddProd R).divisors,
          w d * ((((chenTripleSet z₀ y₀ N).card : ℝ) / 4) * (1 / (d.totient : ℝ))) =
        (((chenTripleSet z₀ y₀ N).card : ℝ) / 4) *
          ∑ d ∈ (oddProd R).divisors, w d * (1 / (d.totient : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    have hrem_le : ∑ d ∈ (oddProd R).divisors,
          (if (d : ℝ) < D then chenTripleDiscrepancy z₀ y₀ N (8 * d) else 0) ≤
        ∑ q ∈ Finset.Icc 1 Q, chenTripleDiscrepancy z₀ y₀ N q := by
      rw [← Finset.sum_filter]
      let S : Finset ℕ := (oddProd R).divisors.filter fun d : ℕ ↦ (d : ℝ) < D
      have hinj : Set.InjOn (fun d : ℕ ↦ 8 * d) (S : Set ℕ) := fun a _ b _ h ↦ by dsimp at h; omega
      have hsub : S.image (fun d ↦ 8 * d) ⊆ Finset.Icc 1 Q := fun q hq ↦ by
        rcases Finset.mem_image.mp hq with ⟨d, hd, rfl⟩
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
        have hd_lt : (d : ℝ) < D := (Finset.mem_filter.mp hd).2
        have h8d_lt : (8 * d : ℕ) < Q + 1 := by
          have : ((8 * d : ℕ) : ℝ) < (Q : ℝ) + 1 := by push_cast; linarith
          exact_mod_cast this
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      calc ∑ d ∈ S, chenTripleDiscrepancy z₀ y₀ N (8 * d)
          = ∑ q ∈ S.image (fun d ↦ 8 * d), chenTripleDiscrepancy z₀ y₀ N q :=
            (Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)).symm
        _ ≤ ∑ q ∈ Finset.Icc 1 Q, chenTripleDiscrepancy z₀ y₀ N q :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ chenTripleDiscrepancy_nonneg _ _ _ _
    linarith
  linarith

private lemma chen_term3_mod32_rem_comb {X Y C_M ε δ : ℝ} {z₀ y₀ N R Q : ℕ}
    (hY_pos : 0 < Y) (hY1 : 1 ≤ Y) (hlogY : 64 ≤ Real.log Y)
    (hlogX_ge : Real.log Y ≤ Real.log X) (hX_pos : 0 < X)
    (hCM : 0 < C_M) (hε : 0 < ε) (hδ : 0 < δ) (hδ_2000 : δ ≤ 1 / 2000) (hδ_le_eps : δ ≤ ε)
    (hbig : 10 ^ 6 * (C_M + 1) / (cOdd * δ) ≤ Real.log Y)
    (hR_le : (R : ℝ) ≤ Y ^ (1 / 4 : ℝ))
    (hY_to_X : Y / (Real.log Y) ^ 2 ≤ (1 + δ) ^ 3 * (X / 2) / (Real.log X) ^ 2)
    (hbvY' : ∑ q ∈ Finset.Icc 1 Q, chenTripleDiscrepancy z₀ y₀ N q ≤ Y / (Real.log Y) ^ (3 : ℝ)) :
    (R : ℝ) + ∑ q ∈ Finset.Icc 1 Q, chenTripleDiscrepancy z₀ y₀ N q ≤
      (ε / 2) * (cOdd / 16) * X / (Real.log X) ^ 2 := by
  have hc := cOdd_pos
  have hlogY_pos : 0 < Real.log Y := by linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  have hlog_ge : 64 / (ε * cOdd) ≤ Real.log Y := by
    have h1 : 64 / (ε * cOdd) ≤ 64 / (δ * cOdd) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos hδ hc) (mul_le_mul_of_nonneg_right hδ_le_eps hc.le)
    have h2 : (64 : ℝ) ≤ 10 ^ 6 * (C_M + 1) := by linarith
    have h3 : 64 / (δ * cOdd) ≤ 10 ^ 6 * (C_M + 1) / (cOdd * δ) := by
      rw [mul_comm δ cOdd]; exact div_le_div_of_nonneg_right h2 (mul_pos hc hδ).le
    exact (h1.trans h3).trans hbig
  have h13 : (1 + δ) ^ 3 ≤ 2 := by
    have hsq : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith only [hδ, hδ_2000]
    have hcu : (1 + δ) ^ 3 = (1 + δ) ^ 2 * (1 + δ) := by ring
    nlinarith only [hsq, hcu, hδ, hδ_2000]
  have hbv_le : Y / (Real.log Y) ^ (3 : ℝ) ≤ (ε / 4) * (cOdd / 16) * X / (Real.log X) ^ 2 := by
    have hpow3 : (Real.log Y) ^ (3 : ℝ) = (Real.log Y) ^ 2 * Real.log Y := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have h1 : Y / (Real.log Y) ^ (3 : ℝ) = (Y / (Real.log Y) ^ 2) / Real.log Y := by
      rw [hpow3, div_div]
    have h2 : (Y / (Real.log Y) ^ 2) / Real.log Y ≤
        ((1 + δ) ^ 3 * (X / 2) / (Real.log X) ^ 2) / (64 / (ε * cOdd)) :=
      div_le_div₀ (by positivity) hY_to_X (by positivity) hlog_ge
    have h4 : ((1 + δ) ^ 3 * (X / 2) / (Real.log X) ^ 2) / (64 / (ε * cOdd)) =
        ((1 + δ) ^ 3 / 2) * ((ε / 4) * (cOdd / 16) * X / (Real.log X) ^ 2) := by
      field_simp [hε.ne', hc.ne', hlogX_pos.ne']; ring
    rw [h1]; refine h2.trans (h4 ▸ ?_)
    have hnn : 0 ≤ (ε / 4) * (cOdd / 16) * X / (Real.log X) ^ 2 := by positivity
    nlinarith only [h13, hnn]
  have hR_small : (R : ℝ) ≤ Y / (Real.log Y) ^ (3 : ℝ) := by
    have h1 : (Real.log Y) ^ (3 : ℝ) ≤ Y ^ (3 / 4 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have h12_1 : (12 : ℝ) ≤ Y ^ (1 / 12 : ℝ) := by
        have : Real.exp 5 ≤ Y ^ (1 / 12 : ℝ) := by
          rw [Real.rpow_def_of_pos hY_pos]; exact Real.exp_le_exp.mpr (by linarith)
        have h5 : (2 : ℝ) ^ 5 ≤ Real.exp 5 := by
          have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 5
          rw [← Real.exp_nat_mul] at h; simpa using h
        linarith
      have hlog12 : Real.log Y ≤ 12 * Y ^ (1 / 12 : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hY_pos (1 / 12 : ℝ))
        rw [Real.log_rpow hY_pos] at h; linarith
      have hlog_le_Y16 : Real.log Y ≤ Y ^ (1 / 6 : ℝ) := by
        calc Real.log Y ≤ 12 * Y ^ (1 / 12 : ℝ) := hlog12
          _ ≤ Y ^ (1 / 12 : ℝ) * Y ^ (1 / 12 : ℝ) := mul_le_mul_of_nonneg_right h12_1 (by positivity)
          _ = Y ^ (1 / 6 : ℝ) := by rw [← Real.rpow_add hY_pos]; norm_num
      have hcube := pow_le_pow_left₀ hlogY_pos.le hlog_le_Y16 3
      rw [← Real.rpow_natCast (Y ^ (1 / 6 : ℝ)) 3, ← Real.rpow_mul hY_pos.le] at hcube
      exact hcube.trans (Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num))
    rw [le_div_iff₀ (by positivity)]
    calc (R : ℝ) * (Real.log Y) ^ (3 : ℝ) ≤ Y ^ (1 / 4 : ℝ) * Y ^ (3 / 4 : ℝ) :=
          mul_le_mul hR_le h1 (by positivity) (by positivity)
      _ = Y := by rw [← Real.rpow_add hY_pos]; norm_num
  linarith [hbvY', hbv_le, hR_small,
    show (ε / 4) * (cOdd / 16) * X / (Real.log X) ^ 2 +
      (ε / 4) * (cOdd / 16) * X / (Real.log X) ^ 2 =
      (ε / 2) * (cOdd / 16) * X / (Real.log X) ^ 2 by ring]

/-- **Term 3 Switching Upper Bound (`q ≡ 5 (mod 32)`)**: evaluating `exists_chenTriple_bombieri_vinogradov`
and `chenTripleSet_card_upper` directly at `Y = (X + 1) / 2` (so `⌊(Y - 1) / 2⌋₊ = ⌊(X - 1) / 4⌋₊`),
eventually `|Term 3| ≤ (2 * A_bar * (3684 / 10000) + ε) * (cOdd / 16) * X / (Real.log X) ^ 2`. -/
lemma chen_term3_upper_mod32 {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop,
      let z₀ := ⌊((X + 1) / 2) ^ (1 / 8 : ℝ)⌋₊
      let y₀ := ⌊((X + 1) / 2) ^ (1 / 3 : ℝ)⌋₊
      let N := ⌊(X - 1) / 4⌋₊
      (((chenTripleSet z₀ y₀ N).filter fun n ↦ n % 8 = 1 ∧ (4 * n + 1).Prime).card : ℝ) ≤
        (2 * A_bar * (3684 / 10000) + ε) * (cOdd / 16) * X / (Real.log X) ^ 2 := by
  obtain ⟨C_err, hCerr, hUpper⟩ := exists_linear_sieve_upper
  obtain ⟨C_M, hCM, hMert⟩ := exists_oddDensity_mertens
  have hc := cOdd_pos
  have hA_pos : 0 < A_bar := by unfold A_bar; norm_num
  set δ : ℝ := min (1 / 2000 : ℝ) (ε / (100 * A_bar + 100))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_2000 : δ ≤ 1 / 2000 := min_le_left _ _
  have hδ_eps : δ ≤ ε / (100 * A_bar + 100) := min_le_right _ _
  have hY_tendsto : Tendsto (fun X : ℝ ↦ (X + 1) / 2) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const (by norm_num)
  filter_upwards [
    hY_tendsto.eventually (exists_chenTriple_bombieri_vinogradov (ε := δ / 2) (B := 3) (by positivity) (by norm_num)),
    hY_tendsto.eventually (chenTripleSet_card_upper (ε := δ) hδ),
    hY_tendsto.eventually (eventually_ge_atTop (Real.exp (max 64 (max (10 ^ 6 * (C_M + 1) / (cOdd * δ))
      ((10 ^ 5 * C_err / δ) ^ (10 : ℝ)))))),
    hY_tendsto.eventually (eventually_ge_atTop ((16 : ℝ) ^ (2 / δ)))] with X hbvY hcardY hYexp hY16
  intro z₀ y₀ N
  set Y : ℝ := (X + 1) / 2
  have hN_eq : N = ⌊(Y - 1) / 2⌋₊ := by
    dsimp only [N, Y]; congr 1; ring
  have hlogY_max : max 64 (max (10 ^ 6 * (C_M + 1) / (cOdd * δ))
      ((10 ^ 5 * C_err / δ) ^ (10 : ℝ))) ≤ Real.log Y := by
    simpa [Y, Real.log_exp] using Real.log_le_log (Real.exp_pos _) hYexp
  have hlogY : 64 ≤ Real.log Y := (le_max_left _ _).trans hlogY_max
  have hlogY_pos : 0 < Real.log Y := by linarith
  have hY_pos : 0 < Y := lt_of_lt_of_le (Real.exp_pos _) hYexp
  have hY1 : 1 ≤ Y := le_trans (Real.one_le_exp (by positivity)) hYexp
  have hX_pos : 0 < X := by dsimp [Y] at hY1; linarith
  have hY_le_X : Y ≤ X := by dsimp [Y] at hY1 ⊢; linarith
  have hlogX_ge : Real.log Y ≤ Real.log X := Real.log_le_log hY_pos hY_le_X
  have h1_le_dlogY : 1 ≤ δ * Real.log Y := by
    have h1 := Real.log_le_log (by positivity) hY16
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 16)] at h1
    have hlog16 : (1 : ℝ) ≤ Real.log 16 := by
      have : Real.exp 1 ≤ (16 : ℝ) := by linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) this
    have h2 : (2 / δ) * 1 ≤ (2 / δ) * Real.log 16 := mul_le_mul_of_nonneg_left hlog16 (by positivity)
    have h3 : 2 / δ ≤ Real.log Y := by linarith
    have h4 := (div_le_iff₀ hδ).mp h3
    linarith
  have hlogX_le : Real.log X ≤ Real.log Y * (1 + δ) := by
    have hX_le_2Y : X ≤ 2 * Y := by dsimp [Y]; linarith
    have h1 := Real.log_le_log hX_pos hX_le_2Y
    rw [Real.log_mul (by norm_num) hY_pos.ne'] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have h2Y_le : 2 * Y ≤ X * (1 + δ) := by
    have hX_big : 1 / δ ≤ X := by
      have h1 : Real.log Y ≤ Y := by linarith [Real.add_one_le_exp (Real.log Y), Real.exp_log hY_pos]
      have h2 : 1 / δ ≤ Real.log Y := (div_le_iff₀ hδ).mpr (by linarith)
      linarith
    have h1 : 1 ≤ δ * X := by linarith [(div_le_iff₀ hδ).mp hX_big]
    dsimp [Y]; linarith
  -- Apply `exists_linear_sieve_upper` at `R = ⌊Y^(1/4)⌋₊`, `D = Y^(1/2 - δ)`:
  set R : ℕ := ⌊Y ^ (1 / 4 : ℝ)⌋₊
  set D : ℝ := Y ^ (1 / 2 - δ)
  set Q : ℕ := ⌊Y ^ (1 / 2 - δ / 2)⌋₊
  have hR_ge3 : 3 ≤ R := Nat.le_floor <| by
    have h1 : Real.exp 16 ≤ Y ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos hY_pos]; exact Real.exp_le_exp.mpr (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 16 := by
      have h22 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
      rw [← Real.exp_nat_mul] at h22; norm_num at h22
      linarith [Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 16)]
    push_cast; exact h3.trans h1
  have hR_le : (R : ℝ) ≤ Y ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hR_r : Y ^ (1 / 4 : ℝ) / 2 ≤ (R : ℝ) := by
    have h2 : (2 : ℝ) ≤ Y ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_def_of_pos hY_pos]
      linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log Y * (1 / 4))]
    linarith [Nat.lt_floor_add_one (Y ^ (1 / 4 : ℝ))]
  have hD_ge2 : 2 ≤ D := by
    dsimp only [D]; rw [Real.rpow_def_of_pos hY_pos]
    have h1 : (1 : ℝ) ≤ Real.log Y * (1 / 2 - δ) := by nlinarith only [hlogY, hδ, hδ_2000]
    linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr h1]
  have hlogD : Real.log D = (1 / 2 - δ) * Real.log Y := by
    dsimp only [D]; rw [Real.log_rpow hY_pos]
  have hlogR_le : Real.log (R : ℝ) ≤ (1 / 4 : ℝ) * Real.log Y := by
    have h := Real.log_le_log (by positivity) hR_le
    rwa [Real.log_rpow hY_pos] at h
  have hlogR_ge : (1 / 4 : ℝ) * Real.log Y - 1 ≤ Real.log (R : ℝ) := by
    have h := Real.log_le_log (by positivity) hR_r
    rw [Real.log_div (by positivity) two_ne_zero, Real.log_rpow hY_pos] at h
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hlogR_pos : 0 < Real.log (R : ℝ) := by linarith
  set s₃ : ℝ := Real.log D / Real.log (R : ℝ)
  have hs₃_ge1 : 1 ≤ s₃ := by
    dsimp only [s₃]; rw [le_div_iff₀ hlogR_pos, hlogD]; nlinarith only [hlogY, hδ, hδ_2000, hlogR_le]
  have hs₃_le3 : s₃ ≤ 3 := by
    dsimp only [s₃]; rw [div_le_iff₀ hlogR_pos, hlogD]; nlinarith only [hlogY, hδ, hδ_2000, hlogR_ge]
  obtain ⟨w, hw_abs, _, hw_le_D, hw_moeb, hw_sum⟩ := hUpper R D (by omega) hD_ge2 hs₃_ge1
  have h8D_le_Q : 8 * D ≤ (Q : ℝ) + 1 := by
    have h8 : (8 : ℝ) ≤ Y ^ (δ / 2) := by
      have h16 := Real.rpow_le_rpow (by positivity) hY16 (by positivity : 0 ≤ δ / 2)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16),
        show (2 / δ) * (δ / 2) = 1 by field_simp [hδ.ne'], Real.rpow_one] at h16
      linarith
    have h1 := mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hY_pos.le (1 / 2 - δ))
    rw [← Real.rpow_add hY_pos, show δ / 2 + (1 / 2 - δ) = 1 / 2 - δ / 2 by ring] at h1
    linarith [Nat.lt_floor_add_one (Y ^ (1 / 2 - δ / 2))]
  have hdecomp := chen_term3_mod32_decompose (z₀ := z₀) (y₀ := y₀) (N := N)
    hw_abs hw_le_D hw_moeb h8D_le_Q
  have hFbar_s3 : Fbar s₃ = A_bar / s₃ := by unfold Fbar; rw [ite_eq_left hs₃_le3]
  have hhPlus_s3 : hPlus s₃ ≤ 4 := by
    have hm := hPlus_antitone (a := 1) (b := s₃) (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr hs₃_ge1) hs₃_ge1
    have h1 : hPlus 1 ≤ 4 := by
      unfold hPlus; simp only [show (1 : ℝ) < 3 by norm_num, ↓reduceIte]
      linarith [Real.log_two_lt_d9]
    linarith
  have hbig : 10 ^ 6 * (C_M + 1) / (cOdd * δ) ≤ Real.log Y :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hlogY_max)
  have hV_ub : oddDensity R ≤ (cOdd / Real.log (R : ℝ)) * (1 + δ) := by
    have h1 : oddDensity R - cOdd / Real.log (R : ℝ) ≤ C_M / (Real.log (R : ℝ)) ^ 2 := by
      have h := (abs_le.mp (hMert (R : ℝ) (by exact_mod_cast hR_ge3))).2
      rwa [Nat.floor_natCast] at h
    have h2 : C_M / (Real.log (R : ℝ)) ^ 2 ≤ δ * (cOdd / Real.log (R : ℝ)) := by
      have hlogR_big : (1 / 5 : ℝ) * Real.log Y ≤ Real.log (R : ℝ) := by linarith
      rw [show δ * (cOdd / Real.log (R : ℝ)) = (δ * cOdd * Real.log (R : ℝ)) / (Real.log (R : ℝ)) ^ 2 by
        field_simp [hlogR_pos.ne']]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have hbig' := (div_le_iff₀ (mul_pos hc hδ)).mp hbig
      have h1 := mul_le_mul_of_nonneg_right hlogR_big (mul_pos hc hδ).le
      linarith only [hbig', h1, hCM]
    linarith
  have hlogD10 : C_err * hPlus s₃ / (Real.log D) ^ (1 / 10 : ℝ) ≤ δ := by
    have hlogD_ge : (1 / 4 : ℝ) * Real.log Y ≤ Real.log D := by
      rw [hlogD]; nlinarith only [hlogY, hδ, hδ_2000]
    have hbigD : (10 ^ 5 * C_err / δ) ^ (10 : ℝ) ≤ Real.log Y :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hlogY_max)
    have hpow : (10 ^ 5 * C_err / δ) / 4 ≤ (Real.log D) ^ (1 / 10 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hbigD (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_mul (by positivity), show (10 : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] at h1
      have h2 := Real.rpow_le_rpow (by positivity) hlogD_ge (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [Real.mul_rpow (by norm_num) hlogY_pos.le] at h2
      have h14 : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 / 10 : ℝ) := by
        have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num) (by norm_num : (1 / 10 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at h
      have h3 := mul_le_mul_of_nonneg_right h14 (Real.rpow_nonneg hlogY_pos.le (1 / 10 : ℝ))
      have h4 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      linarith
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
    have h1 : 4 * C_err ≤ δ * ((10 ^ 5 * C_err / δ) / 4) := by field_simp [hδ.ne']; linarith
    have h2 : C_err * hPlus s₃ ≤ 4 * C_err := by nlinarith only [hCerr, hhPlus_s3]
    nlinarith only [h1, h2, hpow, hδ]
  have hsieve_val : (Fbar s₃ + C_err * hPlus s₃ / (Real.log D) ^ (1 / 10 : ℝ)) * oddDensity R ≤
      (2 * A_bar + (8 * A_bar + 10) * δ) * (cOdd / Real.log Y) := by
    have hF_prod : (A_bar / s₃) * (cOdd / Real.log (R : ℝ)) =
        (2 * A_bar / (1 - 2 * δ)) * (cOdd / Real.log Y) := by
      dsimp only [s₃]; rw [hlogD]
      field_simp [hlogR_pos.ne', hlogY_pos.ne', show (1 : ℝ) - 2 * δ ≠ 0 by linarith]
    have h1 : (A_bar / s₃ + δ) * ((cOdd / Real.log (R : ℝ)) * (1 + δ)) =
        ((2 * A_bar / (1 - 2 * δ)) * (1 + δ) + δ * (1 + δ) * (Real.log Y / Real.log (R : ℝ))) *
          (cOdd / Real.log Y) := by
      rw [add_mul, ← mul_assoc (A_bar / s₃), hF_prod]
      field_simp [hlogR_pos.ne', hlogY_pos.ne']
    have hrat_R : Real.log Y / Real.log (R : ℝ) ≤ 5 := by rw [div_le_iff₀ hlogR_pos]; linarith
    have hcoeff : (2 * A_bar / (1 - 2 * δ)) * (1 + δ) + δ * (1 + δ) * (Real.log Y / Real.log (R : ℝ)) ≤
        2 * A_bar + (8 * A_bar + 10) * δ := by
      have hA_term : (2 * A_bar / (1 - 2 * δ)) * (1 + δ) ≤ 2 * A_bar + 8 * A_bar * δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        have h1 : 2 * (1 + δ) ≤ (2 + 8 * δ) * (1 - 2 * δ) := by nlinarith only [hδ, hδ_2000]
        nlinarith only [h1, hA_pos]
      have hB_term : δ * (1 + δ) * (Real.log Y / Real.log (R : ℝ)) ≤ 10 * δ := by
        have h1 : (1 + δ) * (Real.log Y / Real.log (R : ℝ)) ≤ 10 := by nlinarith only [hδ, hδ_2000, hrat_R]
        nlinarith only [h1, hδ]
      linarith
    have hstep1 : (Fbar s₃ + C_err * hPlus s₃ / (Real.log D) ^ (1 / 10 : ℝ)) * oddDensity R ≤
        (A_bar / s₃ + δ) * ((cOdd / Real.log (R : ℝ)) * (1 + δ)) := by
      rw [hFbar_s3]
      exact mul_le_mul (add_le_add le_rfl hlogD10) hV_ub (oddDensity_pos R).le (by positivity)
    exact hstep1.trans (h1 ▸ mul_le_mul_of_nonneg_right hcoeff (by positivity))
  -- Convert `Y / (Real.log Y)^2` cleanly to `≤ (1 + δ)^3 * (X / 2) / (Real.log X)^2`:
  have hY_to_X : Y / (Real.log Y) ^ 2 ≤ (1 + δ) ^ 3 * (X / 2) / (Real.log X) ^ 2 := by
    have hlogX_pos : 0 < Real.log X := by linarith
    rw [div_le_div_iff₀ (sq_pos_of_pos hlogY_pos) (sq_pos_of_pos hlogX_pos)]
    have hsq : (Real.log X) ^ 2 ≤ (Real.log Y) ^ 2 * (1 + δ) ^ 2 := by
      have := pow_le_pow_left₀ hlogX_pos.le hlogX_le 2
      rwa [mul_pow] at this
    calc Y * (Real.log X) ^ 2
        ≤ Y * ((Real.log Y) ^ 2 * (1 + δ) ^ 2) := mul_le_mul_of_nonneg_left hsq hY_pos.le
      _ = (2 * Y) * ((1 + δ) ^ 2 / 2 * (Real.log Y) ^ 2) := by ring
      _ ≤ (X * (1 + δ)) * ((1 + δ) ^ 2 / 2 * (Real.log Y) ^ 2) :=
          mul_le_mul_of_nonneg_right h2Y_le (by positivity)
      _ = (1 + δ) ^ 3 * (X / 2) * (Real.log Y) ^ 2 := by ring
  have hmain_comb : (((chenTripleSet z₀ y₀ N).card : ℝ) / 4) *
        (∑ d ∈ (oddProd R).divisors, w d * (1 / (d.totient : ℝ))) ≤
      (2 * A_bar * (3684 / 10000) + ε / 2) * (cOdd / 16) * X / (Real.log X) ^ 2 := by
    have hcard_q : ((chenTripleSet z₀ y₀ N).card : ℝ) / 4 ≤
        ((3684 / 10000 + δ) * (Y / (2 * Real.log Y))) / 4 := by
      rw [hN_eq]; exact div_le_div_of_nonneg_right hcardY (by norm_num)
    have hw_le := hw_sum.trans hsieve_val
    have h1 : (((chenTripleSet z₀ y₀ N).card : ℝ) / 4) *
          (∑ d ∈ (oddProd R).divisors, w d * (1 / (d.totient : ℝ))) ≤
        (((3684 / 10000 + δ) * (Y / (2 * Real.log Y))) / 4) *
          ((2 * A_bar + (8 * A_bar + 10) * δ) * (cOdd / Real.log Y)) := by
      calc _ ≤ (((chenTripleSet z₀ y₀ N).card : ℝ) / 4) *
                ((2 * A_bar + (8 * A_bar + 10) * δ) * (cOdd / Real.log Y)) :=
              mul_le_mul_of_nonneg_left hw_le (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard_q (by positivity)
    have hrew1 : (((3684 / 10000 + δ) * (Y / (2 * Real.log Y))) / 4) *
          ((2 * A_bar + (8 * A_bar + 10) * δ) * (cOdd / Real.log Y)) =
        ((3684 / 10000 + δ) * (2 * A_bar + (8 * A_bar + 10) * δ)) *
          ((cOdd / 8) * (Y / (Real.log Y) ^ 2)) := by ring
    have h2 : (cOdd / 8) * (Y / (Real.log Y) ^ 2) ≤
        (1 + δ) ^ 3 * ((cOdd / 16) * X / (Real.log X) ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hY_to_X (show 0 ≤ cOdd / 8 by positivity)
      linarith [show (cOdd / 8) * ((1 + δ) ^ 3 * (X / 2) / (Real.log X) ^ 2) =
        (1 + δ) ^ 3 * ((cOdd / 16) * X / (Real.log X) ^ 2) by ring]
    have hcoeff : (3684 / 10000 + δ) * (2 * A_bar + (8 * A_bar + 10) * δ) * (1 + δ) ^ 3 ≤
        2 * A_bar * (3684 / 10000) + ε / 2 := by
      have hde : (100 * A_bar + 100) * δ ≤ ε := by
        have := (le_div_iff₀ (by positivity : 0 < 100 * A_bar + 100)).mp hδ_eps
        linarith
      have h13 : (1 + δ) ^ 3 ≤ 1 + 4 * δ := by
        have hsq : (1 + δ) ^ 2 ≤ 1 + 3 * δ := by nlinarith only [hδ, hδ_2000]
        have hcu : (1 + δ) ^ 3 = (1 + δ) ^ 2 * (1 + δ) := by ring
        nlinarith only [hsq, hcu, hδ, hδ_2000]
      have hd2 : δ ^ 2 ≤ δ := by nlinarith only [hδ, hδ_2000]
      have hAd2 : A_bar * δ ^ 2 ≤ A_bar * δ := by nlinarith only [hd2, hA_pos]
      have hbase : (3684 / 10000 + δ) * (2 * A_bar + (8 * A_bar + 10) * δ) ≤
          2 * A_bar * (3684 / 10000) + (6 * A_bar + 5) * δ := by
        nlinarith only [hA_pos, hδ, hδ_2000, hd2, hAd2]
      have hstep := mul_le_mul hbase h13 (by positivity) (by positivity)
      have hstep2 : (2 * A_bar * (3684 / 10000) + (6 * A_bar + 5) * δ) * (1 + 4 * δ) ≤
          2 * A_bar * (3684 / 10000) + ε / 2 := by
        nlinarith only [hde, hA_pos, hδ, hδ_2000, hd2, hAd2]
      exact hstep.trans hstep2
    rw [hrew1] at h1
    calc _ ≤ ((3684 / 10000 + δ) * (2 * A_bar + (8 * A_bar + 10) * δ)) *
              ((1 + δ) ^ 3 * ((cOdd / 16) * X / (Real.log X) ^ 2)) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = ((3684 / 10000 + δ) * (2 * A_bar + (8 * A_bar + 10) * δ) * (1 + δ) ^ 3) *
            ((cOdd / 16) * X / (Real.log X) ^ 2) := by ring
      _ ≤ (2 * A_bar * (3684 / 10000) + ε / 2) * ((cOdd / 16) * X / (Real.log X) ^ 2) :=
            mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (2 * A_bar * (3684 / 10000) + ε / 2) * (cOdd / 16) * X / (Real.log X) ^ 2 := by ring
  have hrem_comb : (R : ℝ) + ∑ q ∈ Finset.Icc 1 Q, chenTripleDiscrepancy z₀ y₀ N q ≤
      (ε / 2) * (cOdd / 16) * X / (Real.log X) ^ 2 :=
    chen_term3_mod32_rem_comb hY_pos hY1 hlogY hlogX_ge hX_pos hCM hε hδ hδ_2000
      (hδ_eps.trans (div_le_self hε.le (by linarith))) hbig hR_le hY_to_X (by rw [hN_eq]; exact hbvY)
  linarith [hdecomp, hmain_comb, hrem_comb,
    show (2 * A_bar * (3684 / 10000) + ε / 2) * (cOdd / 16) * X / (Real.log X) ^ 2 +
      (ε / 2) * (cOdd / 16) * X / (Real.log X) ^ 2 =
      (2 * A_bar * (3684 / 10000) + ε) * (cOdd / 16) * X / (Real.log X) ^ 2 by ring]

/-! ### 5. Unconditional Chen `u = 8` Prime Supply for `q ≡ 5 (mod 32)` -/

/-- **Unconditional Chen `u = 8` Prime Supply for `q ≡ 5 (mod 32)`**:
there exists `c > 0` such that eventually for large `X`, at least `c * X / (Real.log X) ^ 2`
primes `q ≤ X` with `q ≡ 5 (mod 32)` have `n = (q - 1) / 4` squarefree, `ω(n) ≤ 2`, and
every prime factor `> ⌊((X + 1) / 2) ^ (1 / 8)⌋₊`. -/
theorem chen_primes_mod_32_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in Filter.atTop,
      let z₀ := ⌊((X + 1) / 2) ^ (1 / 8 : ℝ)⌋₊
      c * X / (Real.log X) ^ 2 ≤
        (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
          q.Prime ∧ q % 32 = 5 ∧ Squarefree ((q - 1) / 4) ∧
          ((q - 1) / 4).primeFactors.card ≤ 2 ∧
          (∀ r : ℕ, r.Prime → r ∣ (q - 1) / 4 → z₀ < r)).card : ℝ) := by
  have hc := cOdd_pos
  refine ⟨(1 / 200 : ℝ) * (cOdd / 16), by positivity, ?_⟩
  have hlog2_pow : Tendsto (fun X : ℝ ↦ (Real.log X) ^ 2 / X ^ (1 / 8 : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 8)).tendsto_div_nhds_zero
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X _
    simp
  filter_upwards [
    chen_term1_lower_mod32 (ε := 1 / 1000) (by norm_num),
    chen_term2_upper_mod32 (ε := 1 / 1000) (by norm_num),
    chen_term3_upper_mod32 (ε := 1 / 1000) (by norm_num),
    eventually_ge_atTop (Real.exp 64),
    hlog2_pow.eventually (eventually_lt_nhds (by positivity : 0 < (1 / 1000 : ℝ) * (cOdd / 16) / 8))] with
      X hT1 hT2 hT3 hXexp hdec
  intro z₀
  set Y : ℝ := (X + 1) / 2
  set y₀ : ℕ := ⌊Y ^ (1 / 3 : ℝ)⌋₊
  set N : ℕ := ⌊(X - 1) / 4⌋₊
  have hX_pos : 0 < X := (Real.exp_pos 64).trans_le hXexp
  have hlogX : 64 ≤ Real.log X := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 64) hXexp
  have hY_pos : 0 < Y := by dsimp [Y]; linarith
  have hY_ge_half : X / 2 ≤ Y := by dsimp [Y]; linarith
  have hz₀_ge3 : 3 ≤ z₀ := Nat.le_floor <| by
    have hlogY : 63 ≤ Real.log Y := by
      have h1 := Real.log_le_log (by positivity) hY_ge_half
      rw [Real.log_div hX_pos.ne' two_ne_zero] at h1
      have : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    have h1 : Real.exp 7 ≤ Y ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hY_pos]; exact Real.exp_le_exp.mpr (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 7 := by
      have h22 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
      rw [← Real.exp_nat_mul] at h22; norm_num at h22
      linarith [Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 7)]
    push_cast; exact h3.trans h1
  let S1 := (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
    q.Prime ∧ q % 32 = 5 ∧ Nat.Coprime ((q - 1) / 4) (oddProd z₀)
  let NonSq := S1.filter fun q ↦ ¬ Squarefree ((q - 1) / 4)
  let Sq := S1.filter fun q ↦ Squarefree ((q - 1) / 4)
  let Good := Sq.filter fun q ↦ ((q - 1) / 4).primeFactors.card ≤ 2
  let SqBig := Sq.filter fun q ↦ 3 ≤ ((q - 1) / 4).primeFactors.card
  have hS1_rough : ∀ q ∈ S1, ∀ r : ℕ, r.Prime → r ∣ (q - 1) / 4 → z₀ < r := fun q hq r hr hrd ↦ by
    rcases Finset.mem_filter.mp hq with ⟨_, _, hq32, hcop⟩
    have hr_odd : Odd r := (Nat.odd_iff.mpr (by omega : ((q - 1) / 4) % 2 = 1)).of_dvd_nat hrd
    have hr3 : 3 ≤ r := by have := hr.two_le; have := Nat.odd_iff.mp hr_odd; omega
    by_contra hle
    have hr_dvd_prod : r ∣ oddProd z₀ :=
      Nat.dvd_of_mem_primeFactors (mem_primeFactors_oddProd.mpr ⟨hr, hr3, by omega⟩)
    exact hr.ne_one (Nat.eq_one_of_dvd_coprimes hcop hrd hr_dvd_prod)
  have hGood_sub : Good ⊆ (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
      q.Prime ∧ q % 32 = 5 ∧ Squarefree ((q - 1) / 4) ∧
      ((q - 1) / 4).primeFactors.card ≤ 2 ∧
      (∀ r : ℕ, r.Prime → r ∣ (q - 1) / 4 → z₀ < r) := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨hqSq, hcard2⟩
    rcases Finset.mem_filter.mp hqSq with ⟨hqS1, hsq⟩
    rcases Finset.mem_filter.mp hqS1 with ⟨hqI, hqP, hq32, _⟩
    exact Finset.mem_filter.mpr ⟨hqI, hqP, hq32, hsq, hcard2, hS1_rough q hqS1⟩
  have hpart1 : (S1.card : ℝ) = (NonSq.card : ℝ) + (Sq.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := S1) (p := fun q ↦ Squarefree ((q - 1) / 4))
    have h1 : (S1.filter fun q ↦ ¬ Squarefree ((q - 1) / 4)) = NonSq := rfl
    rw [h1] at h; exact_mod_cast (by linarith : S1.card = NonSq.card + Sq.card)
  have hpart2 : (Sq.card : ℝ) = (Good.card : ℝ) + (SqBig.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := Sq)
      (p := fun q ↦ ((q - 1) / 4).primeFactors.card ≤ 2)
    have h1 : Sq.filter (fun q ↦ ¬ ((q - 1) / 4).primeFactors.card ≤ 2) = SqBig := by
      ext q; simp only [SqBig, Finset.mem_filter]
      constructor <;> rintro ⟨ha, hb⟩ <;> exact ⟨ha, by omega⟩
    rw [h1] at h; exact_mod_cast h.symm
  -- Bound `NonSq.card ≤ 2 * X / z₀`:
  have hNonSq_le : (NonSq.card : ℝ) ≤ (1 / 1000 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 := by
    have hsub : NonSq ⊆ (Finset.Icc (z₀ + 1) ⌊X⌋₊).biUnion fun p ↦
        (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦ 2 ≤ q ∧ p ^ 2 ∣ q - 1 := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqS1, hnsq⟩
      rcases Finset.mem_filter.mp hqS1 with ⟨hqI, hqP, hq32, _⟩
      have hm_pos : 0 < (q - 1) / 4 := by omega
      have hnot_all : ¬ ∀ p : ℕ, p.Prime → ¬ p * p ∣ (q - 1) / 4 := fun hall ↦
        hnsq (Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpp ↦ hall p hp hpp)
      push Not at hnot_all
      obtain ⟨p, hpP, hpp⟩ := hnot_all
      have hp_gt : z₀ < p := hS1_rough q hqS1 p hpP ((dvd_mul_right p p).trans hpp)
      have hp_le : p ≤ ⌊X⌋₊ := by
        have h1 : p ≤ (q - 1) / 4 := Nat.le_of_dvd hm_pos ((dvd_mul_right p p).trans hpp)
        have h2 : q ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hqI).2
        omega
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_Icc.mpr ⟨by omega, hp_le⟩,
        Finset.mem_filter.mpr ⟨hqI, hqP.two_le, ?_⟩⟩
      have hpp' : p ^ 2 ∣ (q - 1) / 4 := by rwa [sq]
      have hquar : 4 * ((q - 1) / 4) = q - 1 := by omega
      exact hquar ▸ dvd_mul_of_dvd_right hpp' 4
    have hcard_ns : (NonSq.card : ℝ) ≤ 2 * X / (z₀ : ℝ) := by
      calc (NonSq.card : ℝ)
          ≤ (((Finset.Icc (z₀ + 1) ⌊X⌋₊).biUnion fun p ↦
              (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦ 2 ≤ q ∧ p ^ 2 ∣ q - 1).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ ≤ ∑ p ∈ Finset.Icc (z₀ + 1) ⌊X⌋₊,
              (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦ 2 ≤ q ∧ p ^ 2 ∣ q - 1).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ p ∈ Finset.Icc (z₀ + 1) ⌊X⌋₊, X / ((p : ℝ) ^ 2) := Finset.sum_le_sum fun p hp ↦ by
            have hp_pos : 1 ≤ p := by have := (Finset.mem_Icc.mp hp).1; omega
            calc (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦ 2 ≤ q ∧ p ^ 2 ∣ q - 1).card : ℝ)
                ≤ ((⌊X⌋₊ / p ^ 2 : ℕ) : ℝ) :=
                  Nat.cast_le.mpr (card_dvd_sub_one_le (Nat.pow_pos hp_pos) ⌊X⌋₊)
              _ ≤ (⌊X⌋₊ : ℝ) / ((p ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
              _ ≤ X / ((p : ℝ) ^ 2) := by
                  push_cast; exact div_le_div_of_nonneg_right (Nat.floor_le hX_pos.le) (by positivity)
        _ = X * ∑ p ∈ Finset.Icc (z₀ + 1) ⌊X⌋₊, 1 / ((p : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ X * (1 / (z₀ : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le (by omega : 1 ≤ z₀)) hX_pos.le
        _ ≤ 2 * X / (z₀ : ℝ) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hz₀_r : X ^ (1 / 8 : ℝ) / 4 ≤ (z₀ : ℝ) := by
      have hY_pow : X ^ (1 / 8 : ℝ) / 2 ≤ Y ^ (1 / 8 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hY_ge_half (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rw [Real.div_rpow hX_pos.le (by norm_num)] at h1
        have h218 : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 8 : ℝ) ≤ 1)
          rwa [Real.rpow_one] at this
        exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le _) (by positivity) h218).trans h1
      have h2 : (4 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
        rw [Real.rpow_def_of_pos hX_pos]
        have h22 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
        rw [← Real.exp_nat_mul] at h22; norm_num at h22
        linarith [Real.exp_le_exp.mpr (by linarith : (2 : ℝ) ≤ Real.log X * (1 / 8))]
      linarith [Nat.lt_floor_add_one (Y ^ (1 / 8 : ℝ))]
    have hstep2 : 2 * X / (z₀ : ℝ) ≤ 8 * X / X ^ (1 / 8 : ℝ) := by
      have h1 := div_le_div_of_nonneg_left (show 0 ≤ 2 * X by positivity) (by positivity) hz₀_r
      linarith [show 2 * X / (X ^ (1 / 8 : ℝ) / 4) = 8 * X / X ^ (1 / 8 : ℝ) by ring]
    have hstep3 : 8 * X / X ^ (1 / 8 : ℝ) ≤ (1 / 1000 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 := by
      have h1 := (div_lt_iff₀ (Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ))).mp hdec
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ)) (by positivity)]
      have h2 := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ 8 * X by positivity)
      linarith [show 8 * X * ((1 / 1000 : ℝ) * (cOdd / 16) / 8 * X ^ (1 / 8 : ℝ)) =
        (1 / 1000 : ℝ) * (cOdd / 16) * X * X ^ (1 / 8 : ℝ) by ring]
    exact hcard_ns.trans (hstep2.trans hstep3)
  -- Bound `SqBig.card ≤ (1/2) * Term 2 + (1/2) * Term 3`:
  have hSqBig_le : (SqBig.card : ℝ) ≤
      (1 / 2 : ℝ) * (∑ p ∈ (Finset.Ioc z₀ y₀).filter Nat.Prime,
        (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
          q.Prime ∧ q % 32 = 5 ∧ p ∣ (q - 1) / 4 ∧
            Nat.Coprime ((q - 1) / 4) (oddProd z₀)).card : ℝ)) +
      (1 / 2 : ℝ) * (((chenTripleSet z₀ y₀ N).filter fun n ↦ n % 8 = 1 ∧ (4 * n + 1).Prime).card : ℝ) := by
    have hpt : ∀ q ∈ SqBig, (1 : ℝ) ≤
        (1 / 2 : ℝ) * (((Finset.Ioc z₀ y₀).filter fun p : ℕ ↦ p.Prime ∧ p ∣ (q - 1) / 4).card : ℝ) +
        (1 / 2 : ℝ) * (if (q - 1) / 4 ∈ chenTripleSet z₀ y₀ N then 1 else 0) := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqSq, h3⟩
      rcases Finset.mem_filter.mp hqSq with ⟨hq1, hsq⟩
      rcases Finset.mem_filter.mp hq1 with ⟨hqI, hqP, hq32, _⟩
      have hq_le : (q : ℝ) ≤ X := (Nat.cast_le.mpr (Finset.mem_Icc.mp hqI).2).trans (Nat.floor_le hX_pos.le)
      have hn_le : (q - 1) / 4 ≤ N := Nat.le_floor <| by
        have hcast : ((4 * ((q - 1) / 4) + 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (by omega)
        push_cast at hcast; linarith
      have hcube : (q - 1) / 4 < (y₀ + 1) ^ 3 := by
        have hy : Y ^ (1 / 3 : ℝ) < (y₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hpow : Y < ((y₀ : ℝ) + 1) ^ 3 := by
          have h1 := pow_lt_pow_left₀ hy (by positivity) (by decide : 3 ≠ 0)
          rwa [← Real.rpow_natCast (Y ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hY_pos.le,
            show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one] at h1
        have hn_lt : (((q - 1) / 4 : ℕ) : ℝ) < ((y₀ + 1 : ℕ) : ℝ) ^ 3 := by
          have hcast : ((4 * ((q - 1) / 4) + 1 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (by omega)
          push_cast at hcast ⊢; dsimp [Y] at hpow; linarith
        exact_mod_cast hn_lt
      exact chen_weight_of_three_primeFactors (by omega) hn_le hsq (hS1_rough q hq1) hcube h3
    have hsum1 := Finset.sum_le_sum hpt
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum] at hsum1
    have hpart2' : (∑ q ∈ SqBig, (((Finset.Ioc z₀ y₀).filter fun p : ℕ ↦ p.Prime ∧ p ∣ (q - 1) / 4).card : ℝ)) ≤
        ∑ p ∈ (Finset.Ioc z₀ y₀).filter Nat.Prime,
          (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
            q.Prime ∧ q % 32 = 5 ∧ p ∣ (q - 1) / 4 ∧
              Nat.Coprime ((q - 1) / 4) (oddProd z₀)).card : ℝ) := by
      have hrew : ∀ q ∈ SqBig,
          (((Finset.Ioc z₀ y₀).filter fun p : ℕ ↦ p.Prime ∧ p ∣ (q - 1) / 4).card : ℝ) =
            ∑ p ∈ (Finset.Ioc z₀ y₀).filter Nat.Prime, if p ∣ (q - 1) / 4 then (1 : ℝ) else 0 := fun q _ ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext p; simp only [Finset.mem_filter]; tauto
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      refine Nat.cast_le.mpr (Finset.card_le_card fun q hq ↦ ?_)
      rcases Finset.mem_filter.mp hq with ⟨hqSq, hpd⟩
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hqSq).1).1 with ⟨hqI, hqP, hq32, hcop⟩
      exact Finset.mem_filter.mpr ⟨hqI, hqP, hq32, hpd, hcop⟩
    have hpart3' : (∑ q ∈ SqBig, if (q - 1) / 4 ∈ chenTripleSet z₀ y₀ N then (1 : ℝ) else 0) ≤
        (((chenTripleSet z₀ y₀ N).filter fun n ↦ n % 8 = 1 ∧ (4 * n + 1).Prime).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      let S3 := SqBig.filter fun q ↦ (q - 1) / 4 ∈ chenTripleSet z₀ y₀ N
      have hinj : Set.InjOn (fun q ↦ (q - 1) / 4) (S3 : Set ℕ) := fun a ha b hb hab ↦ by
        have ha1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).1).1
        have hb1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).1).1
        have ha32 := (Finset.mem_filter.mp ha1).2.2.1
        have hb32 := (Finset.mem_filter.mp hb1).2.2.1
        dsimp at hab; omega
      have hsub : S3.image (fun q ↦ (q - 1) / 4) ⊆
          (chenTripleSet z₀ y₀ N).filter fun n ↦ n % 8 = 1 ∧ (4 * n + 1).Prime := fun n hn ↦ by
        rcases Finset.mem_image.mp hn with ⟨q, hq, rfl⟩
        rcases Finset.mem_filter.mp hq with ⟨hqSq, htri⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hqSq).1).1 with ⟨_, hqP, hq32, _⟩
        exact Finset.mem_filter.mpr ⟨htri, by omega, by rwa [show 4 * ((q - 1) / 4) + 1 = q by omega]⟩
      exact_mod_cast (Finset.card_image_of_injOn hinj).symm.le.trans (Finset.card_le_card hsub)
    linarith
  have hgood_le : (Good.card : ℝ) ≤
      (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
        q.Prime ∧ q % 32 = 5 ∧ Squarefree ((q - 1) / 4) ∧
        ((q - 1) / 4).primeFactors.card ≤ 2 ∧
        (∀ r : ℕ, r.Prime → r ∣ (q - 1) / 4 → z₀ < r)).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hGood_sub)
  have hmargin : (1 / 200 : ℝ) ≤
      (8 * (1 - d4_bar) - 1 / 1000) -
      (1 / 2) * (2 * A_bar * Real.log 6 + 1 / 1000) -
      (1 / 2) * (2 * A_bar * (3684 / 10000) + 1 / 1000) - 1 / 1000 := by
    have hlog6 := log_six_le
    unfold A_bar d4_bar
    linarith
  have hcomb : (1 / 200 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 ≤
      (8 * (1 - d4_bar) - 1 / 1000) * (cOdd / 16) * X / (Real.log X) ^ 2 -
      (1 / 2) * ((2 * A_bar * Real.log 6 + 1 / 1000) * (cOdd / 16) * X / (Real.log X) ^ 2) -
      (1 / 2) * ((2 * A_bar * (3684 / 10000) + 1 / 1000) * (cOdd / 16) * X / (Real.log X) ^ 2) -
      (1 / 1000 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hmargin (show 0 ≤ (cOdd / 16) * X / (Real.log X) ^ 2 by positivity)
    linarith [show (1 / 200 : ℝ) * ((cOdd / 16) * X / (Real.log X) ^ 2) =
      (1 / 200 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 by ring,
      show ((8 * (1 - d4_bar) - 1 / 1000) -
        (1 / 2) * (2 * A_bar * Real.log 6 + 1 / 1000) -
        (1 / 2) * (2 * A_bar * (3684 / 10000) + 1 / 1000) - 1 / 1000) *
        ((cOdd / 16) * X / (Real.log X) ^ 2) =
        (8 * (1 - d4_bar) - 1 / 1000) * (cOdd / 16) * X / (Real.log X) ^ 2 -
        (1 / 2) * ((2 * A_bar * Real.log 6 + 1 / 1000) * (cOdd / 16) * X / (Real.log X) ^ 2) -
        (1 / 2) * ((2 * A_bar * (3684 / 10000) + 1 / 1000) * (cOdd / 16) * X / (Real.log X) ^ 2) -
        (1 / 1000 : ℝ) * (cOdd / 16) * X / (Real.log X) ^ 2 by ring]
  linarith

/-! ### 6. Aurifeuillean Algebraic Transfer & Headline Theorems -/

/-- For an odd squarefree integer `n > 1` with `ω(n) ≤ 2` and all prime factors `≥ 10`,
`n + 4 ≤ (4 * n).totient`. -/
lemma auri_totient_ge_add_four {n : ℕ} (hn : Odd n) (hn1 : 1 < n) (hsq : Squarefree n)
    (hcard : n.primeFactors.card ≤ 2) (hrough : ∀ r : ℕ, r.Prime → r ∣ n → 10 ≤ r) :
    n + 4 ≤ (4 * n).totient := by
  have h4_cop : Nat.Coprime 4 n := by
    simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hn.coprime_two_left.pow_left 2
  rw [Nat.totient_mul h4_cop, show (4 : ℕ).totient = 2 by decide]
  have hcard_ge1 : 1 ≤ n.primeFactors.card :=
    Finset.card_pos.mpr ⟨Nat.minFac n, Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime hn1.ne', Nat.minFac_dvd n, by omega⟩⟩
  by_cases h1 : n.primeFactors.card = 1
  · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
    have hp_mem : p ∈ n.primeFactors := hp_eq ▸ Finset.mem_singleton_self p
    have hpP := Nat.prime_of_mem_primeFactors hp_mem
    have hpd := Nat.dvd_of_mem_primeFactors hp_mem
    have hp10 : 10 ≤ p := hrough p hpP hpd
    have hn_eq : n = p := by
      have := Nat.prod_primeFactors_of_squarefree hsq
      rw [hp_eq, Finset.prod_singleton] at this; exact this.symm
    rw [hn_eq, Nat.totient_prime hpP]; omega
  · have h2 : n.primeFactors.card = 2 := by omega
    obtain ⟨p, q, hpq, hpair⟩ := Finset.card_eq_two.mp h2
    have hp_mem : p ∈ n.primeFactors := hpair ▸ Finset.mem_insert_self p {q}
    have hq_mem : q ∈ n.primeFactors := hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
    have hpP := Nat.prime_of_mem_primeFactors hp_mem
    have hqP := Nat.prime_of_mem_primeFactors hq_mem
    have hp10 : 10 ≤ p := hrough p hpP (Nat.dvd_of_mem_primeFactors hp_mem)
    have hq10 : 10 ≤ q := hrough q hqP (Nat.dvd_of_mem_primeFactors hq_mem)
    have hn_eq : n = p * q := by
      have := Nat.prod_primeFactors_of_squarefree hsq
      rw [hpair, Finset.prod_pair hpq] at this; exact this.symm
    have hcop : p.Coprime q := (Nat.coprime_primes hpP hqP).mpr hpq
    rw [hn_eq, Nat.totient_mul hcop, Nat.totient_prime hpP, Nat.totient_prime hqP]
    zify [hpP.one_le, hqP.one_le]
    nlinarith

/-- Helper: eventually `2 * (Nat.log 2 (16 * ⌊X⌋₊ + 16) + 1) ≤ ⌊((X + 1) / 2) ^ (1 / 8)⌋₊`. -/
lemma auri_log_bound_eventually :
    ∀ᶠ X : ℝ in Filter.atTop,
      2 * (Nat.log 2 (16 * ⌊X⌋₊ + 16) + 1) ≤ ⌊((X + 1) / 2) ^ (1 / 8 : ℝ)⌋₊ := by
  have hlog : Tendsto (fun X : ℝ ↦ Real.log X / X ^ (1 / 8 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).tendsto_div_nhds_zero
  filter_upwards [eventually_ge_atTop (Real.exp 64),
    hlog.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 100))] with X hXexp hlt
  have hX_pos : 0 < X := (Real.exp_pos 64).trans_le hXexp
  have hlogX : 64 ≤ Real.log X := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 64) hXexp
  set b0 : ℕ := Nat.log 2 (16 * ⌊X⌋₊ + 16)
  have hb0_pow : (2 : ℝ) ^ b0 ≤ (16 * ⌊X⌋₊ + 16 : ℕ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : 16 * ⌊X⌋₊ + 16 ≠ 0)
  have h16_le : ((16 * ⌊X⌋₊ + 16 : ℕ) : ℝ) ≤ 32 * X := by
    push_cast
    have hfl : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX_pos.le
    have hX1 : 1 ≤ X := le_trans (Real.one_le_exp (by positivity)) hXexp
    linarith
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp : Real.exp (1 / 2) < 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp
  have hb0_le : (b0 : ℝ) ≤ 4 * Real.log X := by
    have h1 := Real.log_le_log (by positivity) (hb0_pow.trans h16_le)
    rw [Real.log_pow, Real.log_mul (by norm_num) hX_pos.ne'] at h1
    have hlog32 : Real.log 32 ≤ 4 := by
      have : (32 : ℝ) ≤ Real.exp 4 := by
        have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 4
        rw [← Real.exp_nat_mul] at h; norm_num at h
        have h3 : (32 : ℝ) ≤ (2.5 : ℝ) ^ 4 := by norm_num
        have he : (2.5 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have h4 := pow_le_pow_left₀ (by norm_num) he 4
        rw [← Real.exp_nat_mul] at h4; simpa using h3.trans h4
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) this
    nlinarith only [h1, hlog2_gt, hlog32, hlogX]
  have hY_ge : X ^ (1 / 8 : ℝ) / 2 ≤ ((X + 1) / 2) ^ (1 / 8 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) (by linarith : X / 2 ≤ (X + 1) / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [Real.div_rpow hX_pos.le (by norm_num)] at h1
    have h218 : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 8 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le _) (by positivity) h218).trans h1
  have h1 := (div_lt_iff₀ (Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ))).mp hlt
  have hX18_ge : 16 ≤ X ^ (1 / 8 : ℝ) := by
    rw [Real.rpow_def_of_pos hX_pos]
    have h4 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 4
    rw [← Real.exp_nat_mul] at h4; norm_num at h4
    linarith [Real.exp_le_exp.mpr (by linarith : (4 : ℝ) ≤ Real.log X * (1 / 8))]
  refine Nat.le_floor ?_
  push_cast
  linarith [hb0_le, h1, hY_ge, hX18_ge]

/-- **Filtered Non-Intrinsic, Power-Loss-Free Aurifeuillean Chen Supply**:
extracts a subset `Qgood` of `chen_primes_mod_32_lower` of size `≥ c * X / (log X)^2` where
every `q ∈ Qgood` satisfies `3 ≤ ω(Φ_{factorOrder q}(2))` and `primitiveValue (factorOrder q) =
Φ_{factorOrder q}(2)`. -/
lemma chen_aurifeuillean_good_supply :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in Filter.atTop,
      let z₀ := ⌊((X + 1) / 2) ^ (1 / 8 : ℝ)⌋₊
      ∃ Qgood : Finset ℕ,
        c * X / (Real.log X) ^ 2 ≤ (Qgood.card : ℝ) ∧
        ∀ q ∈ Qgood,
          q ∈ Finset.Icc 1 ⌊X⌋₊ ∧ q.Prime ∧ q % 32 = 5 ∧
          Squarefree ((q - 1) / 4) ∧ ((q - 1) / 4).primeFactors.card ≤ 2 ∧
          (∀ r : ℕ, r.Prime → r ∣ (q - 1) / 4 → z₀ < r) ∧
          factorOrder q = 4 * oddQuarterOrder q ∧
          oddQuarterOrder q ∣ (q - 1) / 4 ∧
          z₀ < oddQuarterOrder q ∧
          (¬ ∃ p : ℕ, intrinsicIndex (factorOrder q) p) ∧
          3 ≤ (Nat.cyclotomicEval (factorOrder q) 2).primeFactors.card := by
  obtain ⟨c, hc, hSupply⟩ := chen_primes_mod_32_lower
  refine ⟨c / 2, by positivity, ?_⟩
  have hlog2_pow : Tendsto (fun X : ℝ ↦ (Real.log X) ^ 2 / X ^ (1 / 8 : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 8)).tendsto_div_nhds_zero
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X _
    simp
  filter_upwards [hSupply, auri_log_bound_eventually, eventually_ge_atTop (Real.exp 64),
    hlog2_pow.eventually (eventually_lt_nhds (by positivity : 0 < c / 24))] with
      X hSupX hblog hXexp hdec
  intro z₀
  have hX_pos : 0 < X := (Real.exp_pos 64).trans_le hXexp
  have hlogX : 64 ≤ Real.log X := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 64) hXexp
  have hz₀_r : X ^ (1 / 8 : ℝ) / 4 ≤ (z₀ : ℝ) := by
    have hY_pow : X ^ (1 / 8 : ℝ) / 2 ≤ ((X + 1) / 2) ^ (1 / 8 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) (by linarith : X / 2 ≤ (X + 1) / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [Real.div_rpow hX_pos.le (by norm_num)] at h1
      have h218 : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 8 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at this
      exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le _) (by positivity) h218).trans h1
    have h4 : (4 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]
      have h22 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
      rw [← Real.exp_nat_mul] at h22; norm_num at h22
      linarith [Real.exp_le_exp.mpr (by linarith : (2 : ℝ) ≤ Real.log X * (1 / 8))]
    linarith [Nat.lt_floor_add_one (((X + 1) / 2) ^ (1 / 8 : ℝ))]
  have hz₀_ge10 : 10 ≤ z₀ := by
    have h40 : (40 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]
      have h26 : (64 : ℝ) ≤ (Real.exp 1) ^ 6 := by
        have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 6
        linarith [show (2 : ℝ) ^ 6 = 64 by norm_num]
      rw [← Real.exp_nat_mul] at h26; norm_num at h26
      linarith [Real.exp_le_exp.mpr (by linarith : (6 : ℝ) ≤ Real.log X * (1 / 8))]
    exact_mod_cast (by linarith : (10 : ℝ) ≤ (z₀ : ℝ))
  let b : ℕ := Nat.log 2 (16 * ⌊X⌋₊ + 16) + 1
  have hb_ge3 : 3 ≤ b := by
    have : 2 ^ 2 ≤ 16 * ⌊X⌋₊ + 16 := by omega
    have h := Nat.le_log_of_pow_le (by decide : 1 < 2) this
    omega
  have h2b_gt : 16 * ⌊X⌋₊ + 16 < 2 ^ b := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  let Npow : ℕ := ⌊X⌋₊ / (4 * z₀) + 2
  let Qset := (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
    q.Prime ∧ q % 32 = 5 ∧ Squarefree ((q - 1) / 4) ∧
    ((q - 1) / 4).primeFactors.card ≤ 2 ∧
    (∀ r : ℕ, r.Prime → r ∣ (q - 1) / 4 → z₀ < r)
  let Qbad1 := Qset.filter fun q ↦ q ∈ fivePowerLoss b Npow
  let Qbad2 := Qset.filter fun q ↦ ∃ p : ℕ, intrinsicIndex (factorOrder q) p
  let Qgood := (Qset.filter fun q ↦ q ∉ fivePowerLoss b Npow).filter
    fun q ↦ ¬ ∃ p : ℕ, intrinsicIndex (factorOrder q) p
  -- Every `q ∈ Qset` has `q > 15` (since `(q-1)/4 > z₀ ≥ 10` or `q = 5` is impossible? Wait: `q = 5` has `(q-1)/4 = 1`! Filter out `q = 5`!).
  -- WAIT: check `q = 5`: `(5-1)/4 = 1`, which is squarefree, `1.primeFactors.card = 0 ≤ 2`, vacuously rough!
  -- So also filter out `q ≤ 15` (at most 1 element `{5}` in `Qbad1` or explicitly `Qsmall`)!
  let Qgood' := Qgood.filter fun q ↦ 15 < q
  have hcard_union : Qset.card ≤ Qgood'.card + Qbad1.card + Qbad2.card + 15 := by
    have hsub : Qset ⊆ Qgood' ∪ Qbad1 ∪ Qbad2 ∪ Finset.Icc 1 15 := fun q hq ↦ by
      by_cases h15 : 15 < q
      · by_cases h1 : q ∈ fivePowerLoss b Npow
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hq, h1⟩)))
        · by_cases h2 : ∃ p : ℕ, intrinsicIndex (factorOrder q) p
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h2⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hq, h1⟩, h2⟩, h15⟩)))
      · have hq1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
        exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hq1, by omega⟩)
    calc Qset.card
        ≤ (Qgood' ∪ Qbad1 ∪ Qbad2 ∪ Finset.Icc 1 15).card := Finset.card_le_card hsub
      _ ≤ (Qgood' ∪ Qbad1 ∪ Qbad2).card + (Finset.Icc 1 15).card := Finset.card_union_le _ _
      _ ≤ (Qgood' ∪ Qbad1).card + Qbad2.card + 15 := by
          have := Finset.card_union_le (Qgood' ∪ Qbad1) Qbad2; simp at *; omega
      _ ≤ Qgood'.card + Qbad1.card + Qbad2.card + 15 := by
          have := Finset.card_union_le Qgood' Qbad1; omega
  have hQbad1_le : Qbad1.card ≤ Npow :=
    (Finset.card_le_card fun q hq ↦ (Finset.mem_filter.mp hq).2).trans (fivePowerLoss_card (by omega) Npow)
  -- Bound `Qbad2.card ≤ ⌊X⌋₊ / z₀ + 1`:
  have hQbad2_le : Qbad2.card ≤ ⌊X⌋₊ / z₀ + 15 := by
    let Qbad2_big := Qbad2.filter fun q ↦ 15 < q
    have hpart_b2 : Qbad2.card ≤ Qbad2_big.card + 15 := by
      have hsub : Qbad2 ⊆ Qbad2_big ∪ Finset.Icc 1 15 := fun q hq ↦ by
        by_cases h15 : 15 < q
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h15⟩)
        · have hq1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
          exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hq1, by omega⟩)
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by simp))
    have h_eq_m : ∀ q ∈ Qbad2_big,
        let p := intrinsicFactor (factorOrder q)
        p.Prime ∧ p ≤ ⌊X⌋₊ / z₀ ∧ q = p * factorOrder p + 1 := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqB2, hq15⟩
      rcases Finset.mem_filter.mp hqB2 with ⟨hqQ, ⟨p, hp_int⟩⟩
      rcases Finset.mem_filter.mp hqQ with ⟨hqI, hqP, hq32, hsq, hcard2, hrough⟩
      have hp_eq : intrinsicFactor (factorOrder q) = p := intrinsicFactor_eq hp_int
      dsimp only; rw [hp_eq]
      have hq8 : q ≡ 5 [MOD 8] := by change q % 8 = 5 % 8; omega
      obtain ⟨hord_eq, hn_dvd, hn_odd, hn_pos, _⟩ := five_exact_order hqP hq8
      have hq4_eq : q / 4 = (q - 1) / 4 := by omega
      rw [hq4_eq] at hn_dvd
      have hn_sq : Squarefree (oddQuarterOrder q) := hsq.squarefree_of_dvd hn_dvd
      rcases hp_int with ⟨hpP, hpO, j, hj_pos, hd_eq⟩
      have hp_dvd_n : p ∣ oddQuarterOrder q := by
        have h1 : p ∣ 4 * oddQuarterOrder q := hord_eq ▸ hd_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
        have h4cop : Nat.Coprime 4 p := by
          simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hpO.coprime_two_left.pow_left 2
        exact h4cop.symm.dvd_of_dvd_mul_left h1
      have hj1 : j = 1 := by
        by_contra hne
        have h2 : p * p ∣ 4 * oddQuarterOrder q :=
          hord_eq ▸ hd_eq ▸ dvd_mul_of_dvd_left (show p * p ∣ p ^ j by rw [← sq]; exact pow_dvd_pow p (by omega)) _
        have h4cop : Nat.Coprime 4 (p * p) := by
          simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using (hpO.mul hpO).coprime_two_left.pow_left 2
        exact hpP.not_isUnit (hn_sq p (h4cop.symm.dvd_of_dvd_mul_left h2))
      subst hj1; rw [pow_one] at hd_eq
      have h4_dvd_ordp : 4 ∣ factorOrder p := by
        have h1 : 4 ∣ p * factorOrder p := hd_eq ▸ hord_eq ▸ dvd_mul_right 4 _
        have h4cop : Nat.Coprime 4 p := by
          simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hpO.coprime_two_left.pow_left 2
        exact h4cop.dvd_of_dvd_mul_left h1
      have hordp_div4_gt1 : 1 < factorOrder p / 4 := by
        by_contra hle
        have hordp_pos : 0 < factorOrder p :=
          Nat.pos_of_dvd_of_pos (factorOrder_dvd_predecessor hpP hpO) (by have := hpP.two_le; omega)
        have hordp4 : factorOrder p = 4 := by
          obtain ⟨t, ht⟩ := h4_dvd_ordp; omega
        have hdvd15 : p ∣ mersenne 4 := factorOrder_dvd.mp (hordp4 ▸ dvd_rfl)
        have h15 : mersenne 4 = 15 := by decide
        rw [h15] at hdvd15
        have hp_gt : z₀ < p := hrough p hpP (hp_dvd_n.trans hn_dvd)
        have : p ≤ 15 := Nat.le_of_dvd (by decide) hdvd15
        -- Even better: `p ∣ 15` and `p.Prime` gives `p ≤ 5`, contradicting `10 ≤ z₀ < p`!
        have hp5 : p ≤ 5 := by
          have h15f : p ∣ 3 * 5 := hdvd15
          rcases hpP.dvd_mul.mp h15f with h3 | h5
          · exact (Nat.le_of_dvd (by decide) h3).trans (by decide)
          · exact Nat.le_of_dvd (by decide) h5
        omega
      obtain ⟨r, hrP, hrd⟩ := Nat.exists_prime_and_dvd (by omega : factorOrder p / 4 ≠ 1)
      have hn_eq_prod : oddQuarterOrder q = p * (factorOrder p / 4) := by
        obtain ⟨t, ht⟩ := h4_dvd_ordp
        have hmul : 4 * oddQuarterOrder q = 4 * (p * t) := by
          rw [← hord_eq, hd_eq, ht]; ring
        have : oddQuarterOrder q = p * t := Nat.mul_left_cancel (by decide : 0 < 4) hmul
        rw [this, ht, Nat.mul_div_cancel_left t (by decide : 0 < 4)]
      have hr_dvd_n : r ∣ oddQuarterOrder q := hn_eq_prod ▸ dvd_mul_of_dvd_right hrd p
      have hr_gt : z₀ < r := hrough r hrP (hr_dvd_n.trans hn_dvd)
      have hr_lt_p : r < p := by
        have h1 : r ∣ factorOrder p := hrd.trans (Nat.div_dvd_of_dvd h4_dvd_ordp)
        have h2 : r ≤ p - 1 := Nat.le_of_dvd (by have := hpP.two_le; omega)
          (h1.trans (factorOrder_dvd_predecessor hpP hpO))
        omega
      have hpf_ge2 : 2 ≤ (oddQuarterOrder q).primeFactors.card := by
        have hsub : ({p, r} : Finset ℕ) ⊆ (oddQuarterOrder q).primeFactors := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Nat.mem_primeFactors.mpr ⟨hpP, hp_dvd_n, hn_pos.ne'⟩
          · rw [Finset.mem_singleton.mp hx']
            exact Nat.mem_primeFactors.mpr ⟨hrP, hr_dvd_n, hn_pos.ne'⟩
        calc 2 = ({p, r} : Finset ℕ).card := (Finset.card_pair hr_lt_p.ne').symm
          _ ≤ (oddQuarterOrder q).primeFactors.card := Finset.card_le_card hsub
      have hpf_eq : (oddQuarterOrder q).primeFactors = ((q - 1) / 4).primeFactors :=
        Finset.eq_of_subset_of_card_le (Nat.primeFactors_mono hn_dvd (by omega)) (by omega)
      have hn_eq_m : oddQuarterOrder q = (q - 1) / 4 := by
        rw [← Nat.prod_primeFactors_of_squarefree hn_sq, hpf_eq,
          Nat.prod_primeFactors_of_squarefree hsq]
      have hq_le : q ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hqI).2
      have hordp_ge_z0 : z₀ < factorOrder p := by
        have h1 : r ≤ factorOrder p := Nat.le_of_dvd (by have := hpP.two_le; omega)
          (hrd.trans (Nat.div_dvd_of_dvd h4_dvd_ordp))
        omega
      have hp_le : p ≤ ⌊X⌋₊ / z₀ := (Nat.le_div_iff_mul_le (by omega)).mpr (by
        have h1 : p * z₀ ≤ p * factorOrder p := Nat.mul_le_mul_left p hordp_ge_z0.le
        rw [← hd_eq, hord_eq, hn_eq_m] at h1; omega)
      exact ⟨hpP, hp_le, by rw [← hd_eq, hord_eq, hn_eq_m]; omega⟩
    have hinj : Set.InjOn (fun q ↦ intrinsicFactor (factorOrder q)) (Qbad2_big : Set ℕ) := by
      intro q₁ hq₁ q₂ hq₂ heq
      have h1 := (h_eq_m q₁ (Finset.mem_coe.mp hq₁)).2.2
      have h2 := (h_eq_m q₂ (Finset.mem_coe.mp hq₂)).2.2
      dsimp only at heq; rw [h1, h2, heq]
    have hsub : Qbad2_big.image (fun q ↦ intrinsicFactor (factorOrder q)) ⊆
        Finset.Icc 1 (⌊X⌋₊ / z₀) := fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      have ⟨hpP, hp_le, _⟩ := h_eq_m q hq
      exact Finset.mem_Icc.mpr ⟨hpP.one_le, hp_le⟩
    have hbig_le : Qbad2_big.card ≤ ⌊X⌋₊ / z₀ := by
      calc Qbad2_big.card = (Qbad2_big.image (fun q ↦ intrinsicFactor (factorOrder q))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (⌊X⌋₊ / z₀)).card := Finset.card_le_card hsub
        _ = ⌊X⌋₊ / z₀ := by simp
    omega
  -- Total removed count `≤ 3 * X / z₀ ≤ 12 * X / X^(1/8) ≤ (c/2) * X / (log X)^2`:
  have hloss_le : ((Qbad1.card + Qbad2.card + 15 : ℕ) : ℝ) ≤ (c / 2) * X / (Real.log X) ^ 2 := by
    have hnat : Qbad1.card + Qbad2.card + 15 ≤ 2 * (⌊X⌋₊ / z₀) + 32 := by
      have : ⌊X⌋₊ / (4 * z₀) ≤ ⌊X⌋₊ / z₀ := Nat.div_le_div_left (by omega) (by omega)
      omega
    have h32_le : (32 : ℝ) ≤ X / (z₀ : ℝ) := by
      have hz_le : (z₀ : ℝ) ≤ X ^ (1 / 8 : ℝ) :=
        (Nat.floor_le (by positivity)).trans
          (Real.rpow_le_rpow (by positivity) (by linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ 64)] : (X + 1) / 2 ≤ X) (by norm_num))
      rw [le_div_iff₀ (by positivity)]
      have hX78 : (32 : ℝ) ≤ X ^ (7 / 8 : ℝ) := by
        rw [Real.rpow_def_of_pos hX_pos]
        have h26 : (64 : ℝ) ≤ (Real.exp 1) ^ 6 := by
          have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 6
          linarith [show (2 : ℝ) ^ 6 = 64 by norm_num]
        rw [← Real.exp_nat_mul] at h26; norm_num at h26
        linarith [Real.exp_le_exp.mpr (by linarith : (6 : ℝ) ≤ Real.log X * (7 / 8))]
      calc 32 * (z₀ : ℝ) ≤ X ^ (7 / 8 : ℝ) * X ^ (1 / 8 : ℝ) :=
            mul_le_mul hX78 hz_le (by positivity) (by positivity)
        _ = X := by rw [← Real.rpow_add hX_pos]; norm_num
    have hreal1 : ((Qbad1.card + Qbad2.card + 15 : ℕ) : ℝ) ≤ 3 * X / (z₀ : ℝ) := by
      have h1 : ((Qbad1.card + Qbad2.card + 15 : ℕ) : ℝ) ≤ 2 * ((⌊X⌋₊ / z₀ : ℕ) : ℝ) + 32 := by
        exact_mod_cast hnat
      have h2 : ((⌊X⌋₊ / z₀ : ℕ) : ℝ) ≤ X / (z₀ : ℝ) :=
        Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hX_pos.le) (by positivity))
      linarith [show 2 * (X / (z₀ : ℝ)) + X / (z₀ : ℝ) = 3 * X / (z₀ : ℝ) by ring]
    have hreal2 : 3 * X / (z₀ : ℝ) ≤ 12 * X / X ^ (1 / 8 : ℝ) := by
      have h1 := div_le_div_of_nonneg_left (show 0 ≤ 3 * X by positivity) (by positivity) hz₀_r
      linarith [show 3 * X / (X ^ (1 / 8 : ℝ) / 4) = 12 * X / X ^ (1 / 8 : ℝ) by ring]
    have hreal3 : 12 * X / X ^ (1 / 8 : ℝ) ≤ (c / 2) * X / (Real.log X) ^ 2 := by
      have h1 := (div_lt_iff₀ (Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ))).mp hdec
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ)) (by positivity)]
      have h2 := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ 12 * X by positivity)
      linarith [show 12 * X * ((c / 24) * X ^ (1 / 8 : ℝ)) = (c / 2) * X * X ^ (1 / 8 : ℝ) by ring]
    exact hreal1.trans (hreal2.trans hreal3)
  refine ⟨Qgood', ?_, fun q hq ↦ ?_⟩
  · have hQ_cast : (Qset.card : ℝ) ≤ (Qgood'.card : ℝ) + ((Qbad1.card + Qbad2.card + 15 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : Qset.card ≤ Qgood'.card + (Qbad1.card + Qbad2.card + 15))
    dsimp only [Qset] at hQ_cast; dsimp only at hSupX
    linarith [show (c / 2) * X / (Real.log X) ^ 2 + (c / 2) * X / (Real.log X) ^ 2 =
      c * X / (Real.log X) ^ 2 by ring]
  · rcases Finset.mem_filter.mp hq with ⟨hqG, hq15⟩
    rcases Finset.mem_filter.mp hqG with ⟨hqG1, hnot_int⟩
    rcases Finset.mem_filter.mp hqG1 with ⟨hqQ, hnot_pow⟩
    rcases Finset.mem_filter.mp hqQ with ⟨hqI, hqP, hq32, hsq, hcard2, hrough⟩
    have hq8 : q ≡ 5 [MOD 8] := by change q % 8 = 5 % 8; omega
    obtain ⟨hord_eq, hn_dvd, hn_odd, hn_pos, hzsig⟩ := five_exact_order hqP hq8
    have hq4_eq : q / 4 = (q - 1) / 4 := by omega
    rw [hq4_eq] at hn_dvd
    have hn_gt1 : 1 < oddQuarterOrder q := five_large_order hqP hq8 hq15
    have hn_sq : Squarefree (oddQuarterOrder q) := hsq.squarefree_of_dvd hn_dvd
    have hn_card2 : (oddQuarterOrder q).primeFactors.card ≤ 2 :=
      (Finset.card_le_card (Nat.primeFactors_mono hn_dvd (by omega))).trans hcard2
    have hn_rough : ∀ r : ℕ, r.Prime → r ∣ oddQuarterOrder q → z₀ < r :=
      fun r hr hrd ↦ hrough r hr (hrd.trans hn_dvd)
    have hn_gt_z0 : z₀ < oddQuarterOrder q := by
      obtain ⟨r, hrP, hrd⟩ := Nat.exists_prime_and_dvd hn_gt1.ne'
      exact lt_of_lt_of_le (hn_rough r hrP hrd) (Nat.le_of_dvd hn_pos hrd)
    have hq3 : q ≡ 2 [MOD 3] := by
      have h3ndvd_n : ¬ 3 ∣ (q - 1) / 4 := fun h3 ↦ by
        have := hrough 3 Nat.prime_three h3; omega
      have h3ndvd_q : ¬ 3 ∣ q := fun h3 ↦ by
        have := ((Nat.dvd_prime hqP).mp h3).resolve_left (by decide)
        omega
      change q % 3 = 2 % 3; omega
    have hht : oddQuarterOrder q + 4 ≤ (4 * oddQuarterOrder q).totient :=
      auri_totient_ge_add_four hn_odd hn_gt1 hn_sq hn_card2 fun r hr hrd ↦
        (by have := hn_rough r hr hrd; omega)
    have hauri_rough : auriRough b (oddQuarterOrder q) := fun r hr hrd ↦ by
      have h1 := hn_rough r hr hrd; omega
    have hq_le : q ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hqI).2
    have hn_le_q4 : oddQuarterOrder q ≤ (q - 1) / 4 := Nat.le_of_dvd (by omega) hn_dvd
    have hhl : 8 * (oddQuarterOrder q + 2) < 2 ^ b := by omega
    have hhu : q < 2 ^ b := by omega
    have hhc : (oddQuarterOrder q).Prime → oddQuarterOrder q % 8 ≠ 1 →
        oddQuarterOrder q + 2 ≤ Npow := fun _ hne1 ↦ by
      have hne_full : oddQuarterOrder q ≠ (q - 1) / 4 := by intro heq; rw [heq] at hne1; omega
      obtain ⟨k, hk⟩ := hn_dvd
      have hk_gt1 : 1 < k := by
        by_contra hle
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl <;> simp at hk <;> omega
      obtain ⟨r, hrP, hrk⟩ := Nat.exists_prime_and_dvd hk_gt1.ne'
      have hr_gt : z₀ < r := hrough r hrP (hk ▸ dvd_mul_of_dvd_right hrk _)
      have hk_ge : z₀ < k := lt_of_lt_of_le hr_gt (Nat.le_of_dvd (by omega) hrk)
      have hmul : oddQuarterOrder q * (4 * z₀) ≤ ⌊X⌋₊ := by
        have h1 : oddQuarterOrder q * z₀ ≤ (q - 1) / 4 := by
          rw [hk]; exact Nat.mul_le_mul_left _ hk_ge.le
        calc oddQuarterOrder q * (4 * z₀) = 4 * (oddQuarterOrder q * z₀) := by ring
          _ ≤ 4 * ((q - 1) / 4) := Nat.mul_le_mul_left 4 h1
          _ ≤ ⌊X⌋₊ := by omega
      have hdiv : oddQuarterOrder q ≤ ⌊X⌋₊ / (4 * z₀) :=
        (Nat.le_div_iff_mul_le (by omega)).mpr hmul
      dsimp only [Npow]; omega
    have h3fac : 3 ≤ (Nat.cyclotomicEval (4 * oddQuarterOrder q) 2).primeFactors.card :=
      auri_three_factors hn_odd hn_gt1 hn_sq hht hauri_rough hb_ge3 hhl hqP hq8 hq3
        hzsig.dvd_cyclotomicEval hhu hhc hnot_pow
    exact ⟨hqI, hqP, hq32, hsq, hcard2, hrough, hord_eq, hn_dvd, hn_gt_z0, hnot_int,
      hord_eq ▸ h3fac⟩

/-- **Headline Theorem 1 (`chen_aurifeuillean_artin_dichotomy`)**:
unconditionally (standard Lean axioms only):
**Either** infinitely many prime exponents `p` satisfy
`3 ≤ (Nat.cyclotomicEval (4 * p) 2).primeFactors.card` (i.e. `2^(2p) + 1` has at least 4 distinct
prime factors),
**OR** Artin's Primitive Root Conjecture holds for base `2` with at least `c * X / (Real.log X) ^ 2`
primes `q ≤ X` (`q ≡ 5 (mod 32)`) having `factorOrder q = q - 1` (i.e. `2` is a full primitive
root modulo `q`) and `3 ≤ (Nat.cyclotomicEval (q - 1) 2).primeFactors.card`. -/
theorem chen_aurifeuillean_artin_dichotomy :
    Set.Infinite {p : ℕ | p.Prime ∧ 3 ≤ (Nat.cyclotomicEval (4 * p) 2).primeFactors.card} ∨
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in Filter.atTop,
      c * X / (Real.log X) ^ 2 ≤
        (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
          q.Prime ∧ q % 32 = 5 ∧ factorOrder q = q - 1 ∧
            3 ≤ (Nat.cyclotomicEval (q - 1) 2).primeFactors.card).card : ℝ) := by
  by_cases hInf :
      Set.Infinite {p : ℕ | p.Prime ∧ 3 ≤ (Nat.cyclotomicEval (4 * p) 2).primeFactors.card}
  · exact Or.inl hInf
  · right
    rw [Set.not_infinite] at hInf
    obtain ⟨B, hB⟩ := hInf.bddAbove
    obtain ⟨c, hc, hGood⟩ := chen_aurifeuillean_good_supply
    refine ⟨c, hc, ?_⟩
    filter_upwards [hGood, eventually_ge_atTop (2 * ((B + 2 : ℕ) : ℝ) ^ (8 : ℝ)),
      eventually_ge_atTop (16 : ℝ)] with X hG hXB hX16
    obtain ⟨Qgood, hQcard, hQprop⟩ := hG
    set z₀ : ℕ := ⌊((X + 1) / 2) ^ (1 / 8 : ℝ)⌋₊
    have hB_lt_z0 : B < z₀ := by
      have h1 : ((B + 2 : ℕ) : ℝ) ≤ ((X + 1) / 2) ^ (1 / 8 : ℝ) := by
        have hY_ge : ((B + 2 : ℕ) : ℝ) ^ (8 : ℝ) ≤ (X + 1) / 2 := by linarith
        have h := Real.rpow_le_rpow (by positivity) hY_ge (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rwa [← Real.rpow_mul (by positivity), show (8 : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one] at h
      have h2 : B + 2 ≤ z₀ := Nat.le_floor h1
      omega
    have hsub : Qgood ⊆ (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
        q.Prime ∧ q % 32 = 5 ∧ factorOrder q = q - 1 ∧
          3 ≤ (Nat.cyclotomicEval (q - 1) 2).primeFactors.card := fun q hq ↦ by
      obtain ⟨hqI, hqP, hq32, hsq, hcard2, hrough, hord_eq, hn_dvd, hn_gt_z0, _, h3fac⟩ :=
        hQprop q hq
      have hfull : oddQuarterOrder q = (q - 1) / 4 := by
        by_contra hne
        have hn_pos : 0 < oddQuarterOrder q := by omega
        obtain ⟨k, hk⟩ := hn_dvd
        have hk_gt1 : 1 < k := by
          by_contra hle
          have : k = 0 ∨ k = 1 := by omega
          rcases this with rfl | rfl <;> simp at hk <;> omega
        have hn_card_lt2 : (oddQuarterOrder q).primeFactors.card < 2 := by
          obtain ⟨r, hrP, hrk⟩ := Nat.exists_prime_and_dvd hk_gt1.ne'
          have hr_ndvd : ¬ r ∣ oddQuarterOrder q := fun hrn ↦
            hrP.not_isUnit (hsq r (hk ▸ mul_dvd_mul hrn hrk))
          have hssub : (oddQuarterOrder q).primeFactors ⊂ ((q - 1) / 4).primeFactors :=
            Finset.ssubset_iff_subset_ne.mpr
              ⟨Nat.primeFactors_mono (hk ▸ dvd_mul_right _ _) (by omega), fun heq ↦ by
                have hrm : r ∈ ((q - 1) / 4).primeFactors :=
                  Nat.mem_primeFactors.mpr ⟨hrP, hk ▸ dvd_mul_of_dvd_right hrk _, by omega⟩
                rw [← heq] at hrm
                exact hr_ndvd (Nat.dvd_of_mem_primeFactors hrm)⟩
          have := Finset.card_lt_card hssub
          omega
        have hn_card1 : (oddQuarterOrder q).primeFactors.card = 1 := by
          have h1 : 1 ≤ (oddQuarterOrder q).primeFactors.card :=
            Finset.card_pos.mpr ⟨Nat.minFac (oddQuarterOrder q),
              Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd _, by omega⟩⟩
          omega
        obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hn_card1
        have hp_mem : p ∈ (oddQuarterOrder q).primeFactors := hp_eq ▸ Finset.mem_singleton_self p
        have hpP := Nat.prime_of_mem_primeFactors hp_mem
        have hn_sq : Squarefree (oddQuarterOrder q) := hsq.squarefree_of_dvd (hk ▸ dvd_mul_right _ _)
        have hn_eq_p : oddQuarterOrder q = p := by
          have := Nat.prod_primeFactors_of_squarefree hn_sq
          rw [hp_eq, Finset.prod_singleton] at this; exact this.symm
        have hp_in : p ∈ {p : ℕ | p.Prime ∧ 3 ≤ (Nat.cyclotomicEval (4 * p) 2).primeFactors.card} :=
          ⟨hpP, by rwa [← hn_eq_p, ← hord_eq]⟩
        have hp_le_B : p ≤ B := hB hp_in
        omega
      have hord_full : factorOrder q = q - 1 := by rw [hord_eq, hfull]; omega
      exact Finset.mem_filter.mpr ⟨hqI, hqP, hq32, hord_full, hord_full ▸ h3fac⟩
    exact hQcard.trans (Nat.cast_le.mpr (Finset.card_le_card hsub))

/-- **Headline Theorem 2 (`chen_aurifeuillean_p2_unconditional`)**:
unconditionally (standard Lean axioms only), there exists `c > 0` such that eventually for
large `X`, at least `c * X ^ (1 / 2) / (Real.log X) ^ (3 / 2)` distinct normalized cyclotomic
values `primitiveValue m` with `0 < m < X`, `m % 8 = 4`, and `m.primeFactors.card ≤ 3` satisfy
`3 ≤ (primitiveValue m).primeFactors.card`. -/
theorem chen_aurifeuillean_p2_unconditional :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in Filter.atTop,
      c * X ^ (1 / 2 : ℝ) / (Real.log X) ^ (3 / 2 : ℝ) ≤
        (((((Finset.range ⌈X⌉₊).filter fun m : ℕ ↦
          0 < m ∧ m % 8 = 4 ∧ m.primeFactors.card ≤ 3).image
          primitiveValue).filter fun v : ℕ ↦ 3 ≤ v.primeFactors.card).card : ℝ) := by
  obtain ⟨c, hc, hGood⟩ := chen_aurifeuillean_good_supply
  refine ⟨c / 3, by positivity, ?_⟩
  filter_upwards [hGood, eventually_ge_atTop (Real.exp 64)] with X hG hXexp
  obtain ⟨Qgood, hQcard, hQprop⟩ := hG
  have hX_pos : 0 < X := (Real.exp_pos 64).trans_le hXexp
  have hlogX : 64 ≤ Real.log X := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 64) hXexp
  have hlogX_pos : 0 < Real.log X := by linarith
  set z₀ : ℕ := ⌊((X + 1) / 2) ^ (1 / 8 : ℝ)⌋₊
  -- Note `factorOrder q = 4 * oddQuarterOrder q > 4 * z₀ ≥ X^(1/8)/2`!
  -- Let `z₁ := ⌊X ^ (1 / 8 : ℝ)⌋₊`: we actually have `z₁ < 4 * z₀ < factorOrder q`!
  set z₁ : ℕ := ⌊X ^ (1 / 8 : ℝ)⌋₊
  have hz₁_ge3 : 3 ≤ z₁ := Nat.le_floor <| by
    have h1 : Real.exp 8 ≤ X ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]; exact Real.exp_le_exp.mpr (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 8 := by
      have h22 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
      rw [← Real.exp_nat_mul] at h22; norm_num at h22
      linarith [Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 8)]
    push_cast; exact h3.trans h1
  have hz₁_r : X ^ (1 / 8 : ℝ) / 2 ≤ (z₁ : ℝ) := by
    have h2 : (2 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]
      linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log X * (1 / 8))]
    linarith [Nat.lt_floor_add_one (X ^ (1 / 8 : ℝ))]
  have hz₁_lt_4z0 : z₁ ≤ 4 * z₀ := by
    have hz₀_r : X ^ (1 / 8 : ℝ) / 4 ≤ (z₀ : ℝ) := by
      have hY_pow : X ^ (1 / 8 : ℝ) / 2 ≤ ((X + 1) / 2) ^ (1 / 8 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by positivity) (by linarith : X / 2 ≤ (X + 1) / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 8)
        rw [Real.div_rpow hX_pos.le (by norm_num)] at h1
        have h218 : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := by
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 8 : ℝ) ≤ 1)
          rwa [Real.rpow_one] at this
        exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hX_pos.le _) (by positivity) h218).trans h1
      have h4 : (4 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
        rw [Real.rpow_def_of_pos hX_pos]
        have h22 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
        rw [← Real.exp_nat_mul] at h22; norm_num at h22
        linarith [Real.exp_le_exp.mpr (by linarith : (2 : ℝ) ≤ Real.log X * (1 / 8))]
      linarith [Nat.lt_floor_add_one (((X + 1) / 2) ^ (1 / 8 : ℝ))]
    have hz₁_le : (z₁ : ℝ) ≤ X ^ (1 / 8 : ℝ) := Nat.floor_le (by positivity)
    exact_mod_cast (by linarith : (z₁ : ℝ) ≤ 4 * (z₀ : ℝ))
  let Mgood := Qgood.image factorOrder
  have hMgood_lb : (Qgood.card : ℝ) / (3 * X ^ (1 / 2 : ℝ) / (Real.log X) ^ (1 / 2 : ℝ)) ≤
      (Mgood.card : ℝ) := by
    have hpart : (Qgood.card : ℝ) =
        ∑ m ∈ Mgood, ((Qgood.filter fun q ↦ factorOrder q = m).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_image factorOrder Qgood
    have hfib : ∀ m ∈ Mgood,
        ((Qgood.filter fun q ↦ factorOrder q = m).card : ℝ) ≤
          3 * X ^ (1 / 2 : ℝ) / (Real.log X) ^ (1 / 2 : ℝ) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨q₀, hq₀, rfl⟩
      obtain ⟨_, _, _, _, _, _, hord_eq, _, hn_gt, _, _⟩ := hQprop q₀ hq₀
      have hm_gt : z₁ < factorOrder q₀ := by omega
      refine factorOrder_fiber_le_three_sqrt hlogX hX_pos hz₁_ge3 hz₁_r hm_gt fun q hq ↦ ?_
      rcases Finset.mem_filter.mp hq with ⟨hqG, hfeq⟩
      obtain ⟨hqI, hqP, hq32, _, _, _, _, _, _, _, _⟩ := hQprop q hqG
      have hqO : Odd q := Nat.odd_iff.mpr (by omega)
      exact ⟨hqI, hqP, hfeq ▸ factorOrder_dvd_predecessor hqP hqO,
        hfeq ▸ factorOrder_dvd.mp dvd_rfl⟩
    have hsum : (Qgood.card : ℝ) ≤
        (Mgood.card : ℝ) * (3 * X ^ (1 / 2 : ℝ) / (Real.log X) ^ (1 / 2 : ℝ)) := by
      rw [hpart]; exact (Finset.sum_le_sum hfib).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    exact (div_le_iff₀ (by positivity)).mpr hsum
  have hinj_pv : Set.InjOn primitiveValue (Mgood : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hm₁) with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hm₂) with ⟨q₂, hq₂, rfl⟩
    obtain ⟨_, hq₁P, _, _, _, _, hord₁, _, hn₁, hi₁, _⟩ := hQprop q₁ hq₁
    obtain ⟨_, hq₂P, _, _, _, _, hord₂, _, hn₂, hi₂, _⟩ := hQprop q₂ hq₂
    exact order_eq_of_primitiveValue_eq (by omega) (by omega) hq₁P hq₂P rfl rfl hi₁ hi₂ heq
  have hmaps_pv : Mgood.image primitiveValue ⊆
      (((Finset.range ⌈X⌉₊).filter fun m : ℕ ↦
        0 < m ∧ m % 8 = 4 ∧ m.primeFactors.card ≤ 3).image primitiveValue).filter
        fun v : ℕ ↦ 3 ≤ v.primeFactors.card := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
    rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
    obtain ⟨hqI, hqP, hq32, _, hcard2, _, hord_eq, hn_dvd, hn_gt, hnot_int, h3fac⟩ := hQprop q hq
    have hq_le : q ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hqI).2
    have hn_le : oddQuarterOrder q ≤ (q - 1) / 4 := Nat.le_of_dvd (by omega) hn_dvd
    have hm_lt_ceil : factorOrder q < ⌈X⌉₊ := by
      have h1 : (factorOrder q : ℝ) < X := by
        have hle : factorOrder q < q := by omega
        have hqR : (q : ℝ) ≤ X := (Nat.cast_le.mpr hq_le).trans (Nat.floor_le hX_pos.le)
        have : (factorOrder q : ℝ) < (q : ℝ) := Nat.cast_lt.mpr hle
        linarith
      exact Nat.lt_ceil.mpr h1
    have hm_mod8 : factorOrder q % 8 = 4 := by
      have hn_odd : Odd (oddQuarterOrder q) :=
        (Nat.odd_iff.mpr (by omega : ((q - 1) / 4) % 2 = 1)).of_dvd_nat hn_dvd
      rcases hn_odd with ⟨t, ht⟩; omega
    have hm_card3 : (factorOrder q).primeFactors.card ≤ 3 := by
      have hn_card2 : (oddQuarterOrder q).primeFactors.card ≤ 2 :=
        (Finset.card_le_card (Nat.primeFactors_mono hn_dvd (by omega))).trans hcard2
      rw [hord_eq, Nat.primeFactors_mul (by decide : (4 : ℕ) ≠ 0) (by omega)]
      have h4f : (4 : ℕ).primeFactors = {2} := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.primeFactors_pow _ (by decide), Nat.prime_two.primeFactors]
      rw [h4f]
      exact (Finset.card_union_le _ _).trans (by simp; omega)
    have hpf_pv : 3 ≤ (primitiveValue (factorOrder q)).primeFactors.card := by
      rw [primitiveValue_eq_cyclotomicEval_of_not_intrinsic hnot_int]
      exact h3fac
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨factorOrder q, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hm_lt_ceil, by omega, hm_mod8, hm_card3⟩, rfl⟩, hpf_pv⟩
  have hfinal_card : (Mgood.card : ℝ) ≤
      (((((Finset.range ⌈X⌉₊).filter fun m : ℕ ↦
        0 < m ∧ m % 8 = 4 ∧ m.primeFactors.card ≤ 3).image primitiveValue).filter
        fun v : ℕ ↦ 3 ≤ v.primeFactors.card).card : ℝ) := by
    exact_mod_cast (Finset.card_image_of_injOn hinj_pv).symm.le.trans (Finset.card_le_card hmaps_pv)
  have hpow_eq : (c * X / (Real.log X) ^ 2) /
        (3 * X ^ (1 / 2 : ℝ) / (Real.log X) ^ (1 / 2 : ℝ)) =
      (c / 3) * X ^ (1 / 2 : ℝ) / (Real.log X) ^ (3 / 2 : ℝ) := by
    have hX12 : X ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hX_pos _).ne'
    have hL12 : (Real.log X) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlogX_pos _).ne'
    have hL32 : (Real.log X) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hlogX_pos _).ne'
    have hX_split : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by
      rw [← Real.rpow_add hX_pos]; norm_num
    have hL_split : (Real.log X) ^ (3 / 2 : ℝ) * (Real.log X) ^ (1 / 2 : ℝ) = (Real.log X) ^ 2 := by
      rw [← Real.rpow_add hlogX_pos, show (3 / 2 : ℝ) + 1 / 2 = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    field_simp [hX12, hL12, hL32, hlogX_pos.ne']
    nlinarith [hX_split, hL_split]
  calc (c / 3) * X ^ (1 / 2 : ℝ) / (Real.log X) ^ (3 / 2 : ℝ)
      = (c * X / (Real.log X) ^ 2) / (3 * X ^ (1 / 2 : ℝ) / (Real.log X) ^ (1 / 2 : ℝ)) := hpow_eq.symm
    _ ≤ (Qgood.card : ℝ) / (3 * X ^ (1 / 2 : ℝ) / (Real.log X) ^ (1 / 2 : ℝ)) :=
        div_le_div_of_nonneg_right hQcard (by positivity)
    _ ≤ (Mgood.card : ℝ) := hMgood_lb
    _ ≤ _ := hfinal_card

end MersennePrimes.ChenAurifeuilleanP2
