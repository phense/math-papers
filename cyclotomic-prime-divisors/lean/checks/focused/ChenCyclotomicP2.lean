module

public import checks.focused.ChenSwitchingBV
public import MersennePrimes.RoughMinus
public import MersennePrimes.RoughPrimePower
public import MersennePrimes.IntrinsicIndex
public import MersennePrimes.PrimitiveCutoff
import PaperLib.NumberTheory.Sieve.LogIntegralEquidistribution
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-!
# Unconditional Elementary `u = 8` Chen `P₂` Dichotomy for Normalized Cyclotomic Values

Combines the elementary Rosser--Iwaniec linear sieve (`LinearSieveBarrier`,
`LinearSieveElementary`), unconditional Bombieri--Vinogradov equidistribution for primes
(`Nat.elliottHalberstamAt_of_lt_half`), and the Chen switching Bombieri--Vinogradov theorem
(`ChenSwitchingBV`) to prove unconditionally (using only standard Lean axioms `propext`,
`Classical.choice`, `Quot.sound` and zero `PaperLib` megatheorems):

1. `chen_primes_mod_eight_lower`: there exists `c > 0` such that eventually for large `X`,
   at least `c * X / (Real.log X) ^ 2` primes `q ≤ X` with `q ≡ 7 (mod 8)` have
   `m = (q - 1) / 2` squarefree, `ω(m) ≤ 2`, and every prime factor `> X ^ (1 / 8)`.
2. `chen_mersenne_semiprime_dichotomy`: either infinitely many prime exponents `p` give
   composite Mersenne numbers `M_p = 2^p - 1`, or there exists `c > 0` such that eventually
   at least `c * X / (Real.log X) ^ 2` distinct odd squarefree semiprimes `m = p₁ p₂ ≤ X`
   with `p₁, p₂ > X ^ (1 / 8)` satisfy `2 ≤ ω(Φ_m(2))`.
3. `chen_cyclotomic_p2_unconditional`: unconditionally, at least
   `c * X ^ (1 / 2) / (log X) ^ (3 / 2)` distinct normalized cyclotomic values
   `primitiveValue m` with `m < X` odd, squarefree, `ω(m) ≤ 2`, and all prime factors
   `> ⌊X ^ (1 / 8)⌋₊` satisfy `2 ≤ ω(primitiveValue m)`.
-/

public section
noncomputable section

namespace MersennePrimes.ChenCyclotomicP2

open Real Finset Filter MersennePrimes MersennePrimes.LinearSieve MersennePrimes.ChenSwitching
open MersennePrimes.Goldfeld
open scoped Classical Topology

/-! ### 1. Elementary Numerical, Arithmetic, and Combinatorial Helpers -/

lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {s : Finset ι} {t : ι → Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s.biUnion t, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h_union : ∑ x ∈ t a ∪ s.biUnion t, f x + ∑ x ∈ t a ∩ s.biUnion t, f x =
        ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := Finset.sum_union_inter
    have h_inter_nn : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x :=
      Finset.sum_nonneg fun x hx ↦ hf x (Finset.mem_biUnion.mpr
        ⟨a, Finset.mem_insert_self a s, (Finset.mem_inter.mp hx).1⟩)
    have h_ih : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x :=
      ih fun x hx ↦ hf x (by
        rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_insert_of_mem hi, hxi⟩)
    linarith

/-- Rational upper bound `log 6 ≤ 1792 / 1000`. -/
lemma log_six_le : Real.log 6 ≤ 1792 / 1000 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hsum : (∑ k ∈ Finset.range 7, ((448 / 1000 : ℝ) ^ k) / (k.factorial : ℝ)) ≤
      Real.exp (448 / 1000) :=
    Real.sum_le_exp_of_nonneg (by norm_num) 7
  have hge : (156517 / 100000 : ℝ) ≤ Real.exp (448 / 1000) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum ⊢; linarith
  have hpow : (156517 / 100000 : ℝ) ^ 4 ≤ (Real.exp (448 / 1000)) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) hge 4
  rw [← Real.exp_nat_mul] at hpow
  have hnum : (6 : ℝ) ≤ (156517 / 100000 : ℝ) ^ 4 := by norm_num
  have hexp : (4 : ℕ) * (448 / 1000 : ℝ) = 1792 / 1000 := by norm_num
  rw [hexp] at hpow
  linarith

/-- Elementary quantitative lower bound for `fbar s` near `s = 4`:
for `s ∈ [7 / 2, 4]`, `1 - d4_bar - 2 * (4 - s) ≤ fbar s`. -/
lemma fbar_near_four {s : ℝ} (hs1 : 7 / 2 ≤ s) (hs2 : s ≤ 4) :
    1 - d4_bar - 2 * (4 - s) ≤ fbar s := by
  unfold fbar f24
  rw [ite_eq_left hs2]
  have hlog : Real.log 3 - Real.log (s - 1) ≤ (2 / 5 : ℝ) * (4 - s) := by
    have hs1_pos : 0 < s - 1 := by linarith
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 3) hs1_pos)
    rw [Real.log_div (by norm_num) hs1_pos.ne'] at h1
    have h2 : 3 / (s - 1) - 1 = (4 - s) / (s - 1) := by
      field_simp [hs1_pos.ne']; ring
    rw [h2] at h1
    have h3 : (4 - s) / (s - 1) ≤ (4 - s) / (5 / 2) :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
    linarith [show (4 - s) / (5 / 2 : ℝ) = (2 / 5) * (4 - s) by ring]
  have hnum_eq : C0_bar + A_bar * Real.log (s - 1) =
      4 * (1 - d4_bar) - A_bar * (Real.log 3 - Real.log (s - 1)) := by
    unfold C0_bar; ring
  have hA_pos : 0 < A_bar := by unfold A_bar; norm_num
  have hnum_lb : 4 * (1 - d4_bar) - A_bar * ((2 / 5 : ℝ) * (4 - s)) ≤
      C0_bar + A_bar * Real.log (s - 1) := by
    rw [hnum_eq]
    have := mul_le_mul_of_nonneg_left hlog hA_pos.le
    linarith
  have hnum_nn : 0 ≤ 4 * (1 - d4_bar) - A_bar * ((2 / 5 : ℝ) * (4 - s)) := by
    unfold A_bar d4_bar; linarith
  have hdiv : (4 * (1 - d4_bar) - A_bar * ((2 / 5 : ℝ) * (4 - s))) / 4 ≤
      (C0_bar + A_bar * Real.log (s - 1)) / s := by
    calc (4 * (1 - d4_bar) - A_bar * ((2 / 5 : ℝ) * (4 - s))) / 4
        ≤ (4 * (1 - d4_bar) - A_bar * ((2 / 5 : ℝ) * (4 - s))) / s :=
          div_le_div_of_nonneg_left hnum_nn (by linarith) hs2
      _ ≤ (C0_bar + A_bar * Real.log (s - 1)) / s :=
          div_le_div_of_nonneg_right hnum_lb (by linarith)
  have hlin : 1 - d4_bar - 2 * (4 - s) ≤
      (4 * (1 - d4_bar) - A_bar * ((2 / 5 : ℝ) * (4 - s))) / 4 := by
    unfold A_bar d4_bar; linarith
  linarith

/-- Chinese Remainder equivalence for `q % 8 = 7 ∧ d ∣ (q - 1) / 2` with odd `d`. -/
private lemma exists_crt_mod_eight_mul_odd {d : ℕ} (hd : Odd d) :
    ∃ a : ℕ, a.Coprime (8 * d) ∧ (8 * d).totient = 4 * d.totient ∧
      ∀ q : ℕ, (q % 8 = 7 ∧ d ∣ (q - 1) / 2) ↔ q % (8 * d) = a % (8 * d) := by
  have hd_pos : 0 < d := by rcases hd with ⟨k, rfl⟩; omega
  have h2_cop_d : Nat.Coprime 2 d := by
    rcases hd with ⟨k, rfl⟩
    rw [Nat.coprime_comm, Nat.Coprime, Nat.gcd_rec]; norm_num
  have h8_cop_d : Nat.Coprime 8 d := by
    simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2_cop_d.pow_left 3
  let crt := Nat.chineseRemainder h8_cop_d 7 1
  have ha8 : crt.val % 8 = 7 := by simpa [Nat.ModEq] using crt.property.1
  have had : crt.val ≡ 1 [MOD d] := crt.property.2
  have ha_cop8 : crt.val.Coprime 8 := by
    have h2a : crt.val.Coprime 2 := (Nat.odd_iff.mpr (by omega : crt.val % 2 = 1)).coprime_two_right
    simpa [show (8 : ℕ) = 2 ^ 3 by norm_num] using h2a.pow_right 3
  have ha_copd : crt.val.Coprime d := by
    have h1 : Nat.gcd crt.val d = Nat.gcd 1 d := Nat.ModEq.gcd_eq had
    simp [Nat.Coprime, h1]
  have htot : (8 * d).totient = 4 * d.totient := by
    rw [Nat.totient_mul h8_cop_d, show (8 : ℕ).totient = 4 by decide]
  refine ⟨crt.val, ha_cop8.mul_right ha_copd, htot, fun q ↦ ?_⟩
  have h1 : q % 8 = 7 ↔ q ≡ crt.val [MOD 8] := by rw [Nat.ModEq, ha8]
  have h2 : (q % 8 = 7 ∧ d ∣ (q - 1) / 2) ↔ (q % 8 = 7 ∧ q ≡ crt.val [MOD d]) := by
    refine and_congr_right fun hq8 ↦ ?_
    have hq1 : 1 ≤ q := by omega
    have hhalf : 2 * ((q - 1) / 2) = q - 1 := by omega
    have hdvd_iff : d ∣ (q - 1) / 2 ↔ d ∣ q - 1 :=
      ⟨fun h ↦ hhalf ▸ dvd_mul_of_dvd_right h 2,
       fun h ↦ h2_cop_d.symm.dvd_of_dvd_mul_left (hhalf.symm ▸ h)⟩
    have hmod_iff : d ∣ q - 1 ↔ q ≡ 1 [MOD d] := by
      rw [← Nat.modEq_iff_dvd' hq1]
      exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    exact hdvd_iff.trans (hmod_iff.trans ⟨fun h ↦ h.trans had.symm, fun h ↦ h.trans had⟩)
  rw [h2, h1]
  exact Nat.modEq_and_modEq_iff_modEq_mul h8_cop_d

/-- Connects filtered prime count in `Icc 1 ⌊X⌋₊` to `Nat.primeCountingMod`. -/
lemma card_primes_mod_eq_primeCountingMod (X : ℝ) (q a : ℕ) :
    ((Finset.Icc 1 ⌊X⌋₊).filter fun p : ℕ ↦ p.Prime ∧ p % q = a % q).card =
      Nat.primeCountingMod X q (a : ℤ) := by
  rw [Nat.primeCountingMod_def]
  congr 1; ext p
  simp only [Finset.mem_filter, Int.natCast_modEq_iff, Nat.ModEq]

lemma seven_order_dvd_half {q : ℕ} (hq : q.Prime) (h8 : q % 8 = 7) :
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

lemma card_dvd_sub_one_le {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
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
    have hpos : 1 ≤ (q - 1) / m := Nat.div_pos (Nat.le_of_dvd (by omega) hmd) (by omega)
    exact Finset.mem_Icc.mpr ⟨hpos, Nat.div_le_div_right (by omega)⟩
  calc S.card
      = (S.image (fun q : ℕ ↦ (q - 1) / m)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 (N / m)).card := Finset.card_le_card hsub
    _ = N / m := by simp

lemma sum_Icc_inv_sq_le {b N : ℕ} (hb : 1 ≤ b) :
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
        field_simp [h1.ne', h2.ne']; ring
      rw [heq]
      exact one_div_le_one_div_of_le (mul_pos h1 h2) (by nlinarith)
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    calc (∑ l ∈ Finset.Icc (b + 1) N, (1 : ℝ) / ((l : ℝ) ^ 2))
        ≤ ∑ l ∈ Finset.Icc (b + 1) N, (1 / ((l : ℝ) - 1) - 1 / (l : ℝ)) := Finset.sum_le_sum hle
      _ = 1 / (b : ℝ) - 1 / (N : ℝ) := htele
      _ ≤ 1 / (b : ℝ) := by linarith [div_pos zero_lt_one hN_pos]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity

lemma odd_of_dvd_oddProd {b d : ℕ} (hd : d ∣ oddProd b) : Odd d := by
  have h2ndvd : ¬ 2 ∣ oddProd b := by
    have := siftProd_coprime 2 b
    exact fun h ↦ by have := Nat.eq_one_of_dvd_coprimes this h dvd_rfl; omega
  exact Nat.odd_iff.mpr (by
    by_contra he; have h2d : 2 ∣ d := by omega
    exact h2ndvd (h2d.trans hd))

/-! ### 2. Term 1: Linear-Sieve Lower Bound for `q ≡ 7 (mod 8)` with `((q-1)/2, P_odd(z₀)) = 1` -/

/-- Finite linear-sieve + Bombieri--Vinogradov lower decomposition for Term 1. -/
private lemma chen_term1_sieve_decompose {X D : ℝ} {z₀ Q : ℕ} {w : ℕ → ℝ}
    (hX2 : 2 ≤ X) (hw_abs : ∀ d : ℕ, |w d| ≤ 1)
    (hw_le_D : ∀ d : ℕ, D ≤ (d : ℝ) → w d = 0)
    (hw_moeb : ∀ m : ℕ, (∑ d ∈ (Nat.gcd m (oddProd z₀)).divisors, w d) ≤
      if Nat.Coprime m (oddProd z₀) then (1 : ℝ) else 0)
    (h8D_le_Q : 8 * D ≤ (Q : ℝ) + 1) :
    (TauCeti.Real.logIntegral X / 4) *
        (∑ d ∈ (oddProd z₀).divisors, w d * (1 / (d.totient : ℝ))) -
      (∑ q ∈ Finset.Icc 1 Q, Nat.maxPrimeCountingLiModErrorInterval X q) ≤
      (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
        q.Prime ∧ q % 8 = 7 ∧ Nat.Coprime ((q - 1) / 2) (oddProd z₀)).card : ℝ) := by
  let Base := (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ q.Prime ∧ q % 8 = 7
  have hcard_eq : (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
        q.Prime ∧ q % 8 = 7 ∧ Nat.Coprime ((q - 1) / 2) (oddProd z₀)).card : ℝ) =
      ∑ q ∈ Base, if Nat.Coprime ((q - 1) / 2) (oddProd z₀) then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext q; simp only [Base, Finset.mem_filter]; tauto
  have hswap : (∑ q ∈ Base, ∑ d ∈ (Nat.gcd ((q - 1) / 2) (oddProd z₀)).divisors, w d) =
      ∑ d ∈ (oddProd z₀).divisors,
        w d * (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
          q.Prime ∧ q % 8 = 7 ∧ d ∣ (q - 1) / 2).card : ℝ) := by
    have h1 : ∀ q ∈ Base,
        (∑ d ∈ (Nat.gcd ((q - 1) / 2) (oddProd z₀)).divisors, w d) =
          ∑ d ∈ (oddProd z₀).divisors, if d ∣ (q - 1) / 2 then w d else 0 := fun q _ ↦ by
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
    have hfeq : Base.filter (fun q ↦ d ∣ (q - 1) / 2) =
        (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦ q.Prime ∧ q % 8 = 7 ∧ d ∣ (q - 1) / 2 := by
      ext q; simp only [Base, Finset.mem_filter]; tauto
    rw [hfeq]
  have hsieve_le : (∑ d ∈ (oddProd z₀).divisors,
        w d * (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
          q.Prime ∧ q % 8 = 7 ∧ d ∣ (q - 1) / 2).card : ℝ)) ≤
      (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
        q.Prime ∧ q % 8 = 7 ∧ Nat.Coprime ((q - 1) / 2) (oddProd z₀)).card : ℝ) := by
    rw [hcard_eq, ← hswap]
    exact Finset.sum_le_sum fun q _ ↦ hw_moeb ((q - 1) / 2)
  have hper : ∀ d ∈ (oddProd z₀).divisors,
      w d * ((TauCeti.Real.logIntegral X / 4) * (1 / (d.totient : ℝ))) -
      w d * (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
        q.Prime ∧ q % 8 = 7 ∧ d ∣ (q - 1) / 2).card : ℝ) ≤
      if (d : ℝ) < D then Nat.maxPrimeCountingLiModErrorInterval X (8 * d) else 0 := fun d hd ↦ by
    by_cases hdD : (d : ℝ) < D
    · simp only [hdD, ↓reduceIte]
      have hd_dvd : d ∣ oddProd z₀ := Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      obtain ⟨a, ha_cop, h8d_tot, ha_iff⟩ := exists_crt_mod_eight_mul_odd (odd_of_dvd_oddProd hd_dvd)
      have hcnt : ((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
            q.Prime ∧ q % 8 = 7 ∧ d ∣ (q - 1) / 2).card =
          Nat.primeCountingMod X (8 * d) (a : ℤ) := by
        rw [← card_primes_mod_eq_primeCountingMod]
        congr 1; ext q; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hI, hP, h8, hdd⟩ ↦ ⟨hI, hP, (ha_iff q).mp ⟨h8, hdd⟩⟩,
               fun ⟨hI, hP, hm⟩ ↦ ⟨hI, hP, (ha_iff q).mpr hm⟩⟩
      rw [hcnt, ← mul_sub]
      have hrew : (TauCeti.Real.logIntegral X / 4) * (1 / (d.totient : ℝ)) =
          TauCeti.Real.logIntegral X / ((8 * d).totient : ℝ) := by
        rw [h8d_tot]; push_cast; ring
      rw [hrew]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_sub_comm]
      have hcopZ : IsCoprime (a : ℤ) ((8 * d : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr ha_cop
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw_abs d)).trans
        (Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModErrorInterval
          hX2 le_rfl (by omega) hcopZ)
    · simp only [hdD, ↓reduceIte, hw_le_D d (not_lt.mp hdD), zero_mul, sub_self, le_refl]
  have hdiff := Finset.sum_le_sum hper
  rw [Finset.sum_sub_distrib] at hdiff
  have hmain_eq : ∑ d ∈ (oddProd z₀).divisors,
        w d * ((TauCeti.Real.logIntegral X / 4) * (1 / (d.totient : ℝ))) =
      (TauCeti.Real.logIntegral X / 4) *
        ∑ d ∈ (oddProd z₀).divisors, w d * (1 / (d.totient : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrem_le : ∑ d ∈ (oddProd z₀).divisors,
        (if (d : ℝ) < D then Nat.maxPrimeCountingLiModErrorInterval X (8 * d) else 0) ≤
      ∑ q ∈ Finset.Icc 1 Q, Nat.maxPrimeCountingLiModErrorInterval X q := by
    rw [← Finset.sum_filter]
    let S : Finset ℕ := (oddProd z₀).divisors.filter fun d : ℕ ↦ (d : ℝ) < D
    have hinj : Set.InjOn (fun d : ℕ ↦ 8 * d) (S : Set ℕ) := fun a _ b _ h ↦ by dsimp at h; omega
    have hsub : S.image (fun d ↦ 8 * d) ⊆ Finset.Icc 1 Q := fun q hq ↦ by
      rcases Finset.mem_image.mp hq with ⟨d, hd, rfl⟩
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
      have hd_lt : (d : ℝ) < D := (Finset.mem_filter.mp hd).2
      have h8d_lt : (8 * d : ℕ) < Q + 1 := by
        have : ((8 * d : ℕ) : ℝ) < (Q : ℝ) + 1 := by push_cast; linarith
        exact_mod_cast this
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc ∑ d ∈ S, Nat.maxPrimeCountingLiModErrorInterval X (8 * d)
        = ∑ q ∈ S.image (fun d ↦ 8 * d), Nat.maxPrimeCountingLiModErrorInterval X q :=
          (Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)).symm
      _ ≤ ∑ q ∈ Finset.Icc 1 Q, Nat.maxPrimeCountingLiModErrorInterval X q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
            Nat.maxPrimeCountingLiModErrorInterval_nonneg X _
  linarith

/-- **Term 1 Lower Bound**: for every `ε > 0`, eventually
`(8 * (1 - d4_bar) - ε) * (cOdd / 4) * X / (log X)^2 ≤ |Term 1|`. -/
lemma chen_term1_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop,
      let z₀ := ⌊X ^ (1 / 8 : ℝ)⌋₊
      (8 * (1 - d4_bar) - ε) * (cOdd / 4) * X / (Real.log X) ^ 2 ≤
        (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
          q.Prime ∧ q % 8 = 7 ∧ Nat.Coprime ((q - 1) / 2) (oddProd z₀)).card : ℝ) := by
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
    eventually_ge_atTop ((16 : ℝ) ^ (2 / δ))] with X hliX hXexp hX16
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
  set D : ℝ := X ^ (1 / 2 - δ)
  have hz₀_ge3 : 3 ≤ z₀ := Nat.le_floor <| by
    have h1 : Real.exp 8 ≤ X ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]; exact Real.exp_le_exp.mpr (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 8 := by
      have h22 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
      rw [← Real.exp_nat_mul] at h22; norm_num at h22
      linarith [Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 8)]
    push_cast; exact h3.trans h1
  have hz₀_le : (z₀ : ℝ) ≤ X ^ (1 / 8 : ℝ) := Nat.floor_le (by positivity)
  have hz₀_r : X ^ (1 / 8 : ℝ) / 2 ≤ (z₀ : ℝ) := by
    have h2 : (2 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]
      linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log X * (1 / 8))]
    linarith [Nat.lt_floor_add_one (X ^ (1 / 8 : ℝ))]
  have hD_ge2 : 2 ≤ D := by
    dsimp only [D]; rw [Real.rpow_def_of_pos hX_pos]
    have h1 : (1 : ℝ) ≤ Real.log X * (1 / 2 - δ) := by nlinarith only [hlogX, hδ, hδ_100]
    linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr h1]
  have hlogD : Real.log D = (1 / 2 - δ) * Real.log X := by
    dsimp only [D]; rw [Real.log_rpow hX_pos]
  have hlogz₀_le : Real.log (z₀ : ℝ) ≤ (1 / 8 : ℝ) * Real.log X := by
    have h := Real.log_le_log (by positivity) hz₀_le
    rwa [Real.log_rpow hX_pos] at h
  have hlogz₀_ge : (1 / 8 : ℝ) * Real.log X - 1 ≤ Real.log (z₀ : ℝ) := by
    have h := Real.log_le_log (by positivity) hz₀_r
    rw [Real.log_div (by positivity) two_ne_zero, Real.log_rpow hX_pos] at h
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := by linarith
  set s₁ : ℝ := Real.log D / Real.log (z₀ : ℝ)
  have hs₁_ge : 4 - 8 * δ ≤ s₁ := by
    dsimp only [s₁]; rw [le_div_iff₀ hlogz₀_pos, hlogD]
    have h1 : (4 - 8 * δ) * Real.log (z₀ : ℝ) ≤ (4 - 8 * δ) * ((1 / 8 : ℝ) * Real.log X) :=
      mul_le_mul_of_nonneg_left hlogz₀_le (by linarith)
    linarith
  have hs₁_ge2 : 2 ≤ s₁ := by linarith
  have hfbar_s1 : 1 - d4_bar - 16 * δ ≤ fbar s₁ := by
    have h4m : 7 / 2 ≤ 4 - 8 * δ := by linarith
    have hstep1 := fbar_near_four (s := 4 - 8 * δ) h4m (by linarith)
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
  obtain ⟨w, hw_abs, _, hw_le_D, hw_moeb, hw_sum⟩ := hLower z₀ D (by omega) hD_ge2 hs₁_ge2
  set Q : ℕ := ⌊X ^ (1 / 2 - δ / 2)⌋₊
  have h8D_le_Q : 8 * D ≤ (Q : ℝ) + 1 := by
    have h8 : (8 : ℝ) ≤ X ^ (δ / 2) := by
      have h16 := Real.rpow_le_rpow (by positivity) hX16 (by positivity : 0 ≤ δ / 2)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16),
        show (2 / δ) * (δ / 2) = 1 by field_simp [hδ.ne'], Real.rpow_one] at h16
      linarith
    have h1 := mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hX_pos.le (1 / 2 - δ))
    rw [← Real.rpow_add hX_pos, show δ / 2 + (1 / 2 - δ) = 1 / 2 - δ / 2 by ring] at h1
    linarith [Nat.lt_floor_add_one (X ^ (1 / 2 - δ / 2))]
  have hdecomp := chen_term1_sieve_decompose hX2 hw_abs hw_le_D hw_moeb h8D_le_Q
  -- Bound main term from below:
  have hli_lb : (1 - δ) * X / Real.log X ≤ TauCeti.Real.logIntegral X := by
    have h1 := (lt_div_iff₀ hX_pos).mp hliX
    rw [div_le_iff₀ hlogX_pos]; linarith
  have hbig : 10 ^ 6 * (C_M + C_bv + 1) / (cOdd * δ) ≤ Real.log X :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hlogX_max)
  have hbig' := (div_le_iff₀ (mul_pos hc hδ)).mp hbig
  have hV_lb : (8 * (1 - δ)) * (cOdd / Real.log X) ≤ oddDensity z₀ := by
    have h1 : cOdd / Real.log (z₀ : ℝ) - C_M / (Real.log (z₀ : ℝ)) ^ 2 ≤ oddDensity z₀ := by
      have h := (abs_le.mp (hMert (z₀ : ℝ) (by exact_mod_cast hz₀_ge3))).1
      rw [Nat.floor_natCast] at h; linarith
    have hlogz₀_big : (1 / 10 : ℝ) * Real.log X ≤ Real.log (z₀ : ℝ) := by linarith
    have h2 : C_M / (Real.log (z₀ : ℝ)) ^ 2 ≤ δ * (cOdd / Real.log (z₀ : ℝ)) := by
      rw [show δ * (cOdd / Real.log (z₀ : ℝ)) = (δ * cOdd * Real.log (z₀ : ℝ)) / (Real.log (z₀ : ℝ)) ^ 2 by
        field_simp [hlogz₀_pos.ne']]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have hcd : 0 < cOdd * δ := mul_pos hc hδ
      have hmul := mul_le_mul_of_nonneg_right hlogz₀_big hcd.le
      linarith only [hbig', hmul, hCM, hCbv]
    have h3 : (1 - δ) * (cOdd / ((1 / 8 : ℝ) * Real.log X)) ≤ (1 - δ) * (cOdd / Real.log (z₀ : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_left hc.le hlogz₀_pos hlogz₀_le) (by linarith)
    linarith [show (1 - δ) * (cOdd / ((1 / 8 : ℝ) * Real.log X)) =
      (8 * (1 - δ)) * (cOdd / Real.log X) by ring]
  have hlogD10 : C_err * hMinus s₁ / (Real.log D) ^ (1 / 10 : ℝ) ≤ δ := by
    have hlogD_ge : (1 / 4 : ℝ) * Real.log X ≤ Real.log D := by
      rw [hlogD]; nlinarith only [hlogX, hδ, hδ_100]
    have hbigD : (10 ^ 5 * C_err / δ) ^ (10 : ℝ) ≤ Real.log X :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hlogX_max)
    have hpow : (10 ^ 5 * C_err / δ) / 4 ≤ (Real.log D) ^ (1 / 10 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hbigD (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_mul (by positivity), show (10 : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] at h1
      have h2 : ((1 / 4 : ℝ) * Real.log X) ^ (1 / 10 : ℝ) ≤ (Real.log D) ^ (1 / 10 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hlogD_ge (by norm_num)
      rw [Real.mul_rpow (by norm_num) hlogX_pos.le] at h2
      have h14 : (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ (1 / 10 : ℝ) := by
        have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
          (by norm_num : (1 / 10 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at h
      have h3 := mul_le_mul_of_nonneg_right h14 (Real.rpow_nonneg hlogX_pos.le (1 / 10 : ℝ))
      have h4 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      linarith
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
    have h1 : 4 * C_err ≤ δ * ((10 ^ 5 * C_err / δ) / 4) := by field_simp [hδ.ne']; linarith
    have h2 : C_err * hMinus s₁ ≤ 4 * C_err := by nlinarith only [hCerr, hhMinus_le]
    nlinarith only [h1, h2, hpow, hδ]
  have hmain_lb : (8 * (1 - d4_bar) - ε / 2) * (cOdd / 4) * X / (Real.log X) ^ 2 ≤
      (TauCeti.Real.logIntegral X / 4) *
        (∑ d ∈ (oddProd z₀).divisors, w d * (1 / (d.totient : ℝ))) := by
    have h1 : 1 - d4_bar - 17 * δ ≤ fbar s₁ - C_err * hMinus s₁ / (Real.log D) ^ (1 / 10 : ℝ) := by
      linarith
    have h1_nn : 0 ≤ 1 - d4_bar - 17 * δ := by unfold d4_bar; linarith
    have h1d_nn : 0 ≤ 1 - δ := by linarith
    have hV_nn : 0 ≤ (8 * (1 - δ)) * (cOdd / Real.log X) := by positivity
    have h2 : (1 - d4_bar - 17 * δ) * ((8 * (1 - δ)) * (cOdd / Real.log X)) ≤
        ∑ d ∈ (oddProd z₀).divisors, w d * (1 / (d.totient : ℝ)) :=
      (mul_le_mul h1 hV_lb hV_nn (by linarith)).trans hw_sum
    have h3 : ((1 - δ) * X / (4 * Real.log X)) *
          ((1 - d4_bar - 17 * δ) * ((8 * (1 - δ)) * (cOdd / Real.log X))) ≤
        (TauCeti.Real.logIntegral X / 4) *
          (∑ d ∈ (oddProd z₀).divisors, w d * (1 / (d.totient : ℝ))) :=
      mul_le_mul (by linarith [div_le_div_of_nonneg_right hli_lb (by norm_num : (0 : ℝ) ≤ 4),
        show (1 - δ) * X / (4 * Real.log X) = ((1 - δ) * X / Real.log X) / 4 by ring])
        h2 (mul_nonneg h1_nn hV_nn) (by linarith [TauCeti.Real.logIntegral_nonneg hX2])
    have hcoeff : 8 * (1 - d4_bar) - ε / 2 ≤ 8 * (1 - δ) * (1 - δ) * (1 - d4_bar - 17 * δ) := by
      have h1m : 1 - 2 * δ ≤ (1 - δ) * (1 - δ) := by nlinarith only [hδ]
      have hmul : (1 - 2 * δ) * (1 - d4_bar - 17 * δ) ≤ (1 - δ) * (1 - δ) * (1 - d4_bar - 17 * δ) :=
        mul_le_mul_of_nonneg_right h1m h1_nn
      have hquad : 1 - d4_bar - 20 * δ ≤ (1 - 2 * δ) * (1 - d4_bar - 17 * δ) := by
        unfold d4_bar; nlinarith only [hδ, hδ_100]
      linarith
    have hrew : ((1 - δ) * X / (4 * Real.log X)) *
          ((1 - d4_bar - 17 * δ) * ((8 * (1 - δ)) * (cOdd / Real.log X))) =
        (8 * (1 - δ) * (1 - δ) * (1 - d4_bar - 17 * δ)) *
          ((cOdd / 4) * X / (Real.log X) ^ 2) := by ring
    calc (8 * (1 - d4_bar) - ε / 2) * (cOdd / 4) * X / (Real.log X) ^ 2
        = (8 * (1 - d4_bar) - ε / 2) * ((cOdd / 4) * X / (Real.log X) ^ 2) := by ring
      _ ≤ (8 * (1 - δ) * (1 - δ) * (1 - d4_bar - 17 * δ)) *
            ((cOdd / 4) * X / (Real.log X) ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = _ := hrew.symm
      _ ≤ _ := h3
  have hbv_ub : ∑ q ∈ Finset.Icc 1 Q, Nat.maxPrimeCountingLiModErrorInterval X q ≤
      (ε / 2) * (cOdd / 4) * X / (Real.log X) ^ 2 := by
    have hbvX := hBV X hX2 (X ^ (1 / 2 - δ / 2)) (by simp [Real.rpow_zero])
    have hpow3 : (Real.log X) ^ (3 : ℝ) = (Real.log X) ^ 2 * Real.log X := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have hle : C_bv * X / (Real.log X) ^ (3 : ℝ) ≤ (ε / 2) * (cOdd / 4) * X / (Real.log X) ^ 2 := by
      rw [hpow3, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : C_bv ≤ (ε / 2) * (cOdd / 4) * Real.log X := by
        have : 8 * C_bv ≤ 10 ^ 6 * (C_M + C_bv + 1) := by linarith
        have hcd : cOdd * δ * Real.log X ≤ cOdd * (ε / 400) * Real.log X := by
          have h := mul_le_mul_of_nonneg_left hδ_eps (mul_pos hc hlogX_pos).le
          linarith
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ X * (Real.log X) ^ 2 by positivity)
      linarith [show X * (Real.log X) ^ 2 * C_bv = C_bv * X * (Real.log X) ^ 2 by ring,
        show X * (Real.log X) ^ 2 * ((ε / 2) * (cOdd / 4) * Real.log X) =
          (ε / 2) * (cOdd / 4) * X * ((Real.log X) ^ 2 * Real.log X) by ring]
    exact hbvX.trans hle
  linarith [show (8 * (1 - d4_bar) - ε) * (cOdd / 4) * X / (Real.log X) ^ 2 =
    (8 * (1 - d4_bar) - ε / 2) * (cOdd / 4) * X / (Real.log X) ^ 2 -
    (ε / 2) * (cOdd / 4) * X / (Real.log X) ^ 2 by ring]

/-! ### 3. Term 2: Prime-Factor Sum `∑_{z₀ < p ≤ y₀} |{q ≤ X : p ∣ (q-1)/2, ((q-1)/2, P_odd(z₀)) = 1}|` -/

/-- Single-bucket upper bound for the Term-2 prime sum
`∑_{z₀ < p ≤ y₀} 1 / ((p - 1) * (1/2 - δ - log p / log X))`. -/
private lemma chen_term2_bucket_upper {X C_mert δ Δ : ℝ} {L j : ℕ}
    (hCm : 0 < C_mert) (hδ : 0 < δ) (hδ_100 : δ ≤ 1 / 100) (hL_pos : (0 : ℝ) < L)
    (hlogX_max : max 64 (10 ^ 5 * (L : ℝ) * (C_mert + 1) / δ) ≤ Real.log X)
    (hX_pos : 0 < X) (hX1 : 1 ≤ X)
    (hΔ_pos : 0 < Δ) (hΔ_le : Δ ≤ δ)
    (hMert : ∀ A B : ℕ, 3 ≤ A → A ≤ B →
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ≤
        Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) + C_mert / Real.log (A : ℝ))
    (u : ℕ → ℝ) (hu_eq : ∀ k, u k = 1 / 8 + (k : ℝ) * Δ)
    (b_pt : ℕ → ℕ) (hb_eq : ∀ k, b_pt k = ⌊X ^ (u k)⌋₊)
    (G : ℝ → ℝ)
    (hj_lo : 1 / 8 ≤ u j) (hj_hi : u (j + 1) ≤ 1 / 3)
    (hG_j : Δ / (u (j + 1) * (1 / 2 - u j)) ≤ G (u (j + 1)) - G (u j)) :
    ∑ p ∈ (Finset.Ioc (b_pt j) (b_pt (j + 1))).filter Nat.Prime,
      (1 : ℝ) / (((p : ℝ) - 1) * (1 / 2 - δ - Real.log (p : ℝ) / Real.log X)) ≤
      (1 + 32 * δ) * (G (u (j + 1)) - G (u j)) + δ / (L : ℝ) := by
  have hlogX : 64 ≤ Real.log X := (le_max_left _ _).trans hlogX_max
  have hlogX_pos : 0 < Real.log X := by linarith
  have hdu : u (j + 1) - u j = Δ := by rw [hu_eq, hu_eq]; push_cast; ring
  have hu_hi : u j ≤ 1 / 3 := by linarith
  have hu1_lo : 1 / 8 ≤ u (j + 1) := by linarith
  have hden_lo : 1 / 8 ≤ 1 / 2 - δ - u (j + 1) := by linarith
  have hmono_b : b_pt j ≤ b_pt (j + 1) := by
    rw [hb_eq, hb_eq]
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
  have hbj_ge3 : 3 ≤ b_pt j := by
    rw [hb_eq]; refine Nat.le_floor ?_
    have h1 : Real.exp 8 ≤ X ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]; exact Real.exp_le_exp.mpr (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 8 := by
      have h22 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
      rw [← Real.exp_nat_mul] at h22; norm_num at h22
      linarith [Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 8)]
    push_cast
    exact h3.trans (h1.trans (Real.rpow_le_rpow_of_exponent_le hX1 hj_lo))
  have hpt : ∀ p ∈ (Finset.Ioc (b_pt j) (b_pt (j + 1))).filter Nat.Prime,
      (1 : ℝ) / (((p : ℝ) - 1) * (1 / 2 - δ - Real.log (p : ℝ) / Real.log X)) ≤
        (1 / (1 / 2 - δ - u (j + 1))) * (1 / ((p : ℝ) - 1)) := fun p hp ↦ by
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1 with ⟨_, hp_hi⟩
    have hp_le : (p : ℝ) ≤ X ^ (u (j + 1)) :=
      (Nat.cast_le.mpr hp_hi).trans (hb_eq (j + 1) ▸ Nat.floor_le (by positivity))
    have hlog_le : Real.log (p : ℝ) / Real.log X ≤ u (j + 1) := by
      rw [div_le_iff₀ hlogX_pos]
      have h := Real.log_le_log (by exact_mod_cast (Finset.mem_filter.mp hp).2.pos) hp_le
      rwa [Real.log_rpow hX_pos] at h
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    rw [one_div_mul_one_div, mul_comm ((p : ℝ) - 1)]
    exact one_div_le_one_div_of_le (mul_pos (by linarith) (by linarith))
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have hm := hMert (b_pt j) (b_pt (j + 1)) hbj_ge3 hmono_b
  have hlog_bj_ge : (1 / 10 : ℝ) * Real.log X ≤ Real.log (b_pt j : ℝ) := by
    have h1 : X ^ (1 / 8 : ℝ) / 2 ≤ (b_pt j : ℝ) := by
      have hpow : X ^ (1 / 8 : ℝ) ≤ X ^ (u j) := Real.rpow_le_rpow_of_exponent_le hX1 hj_lo
      have h2 : (2 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
        rw [Real.rpow_def_of_pos hX_pos]
        linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log X * (1 / 8))]
      rw [hb_eq]; linarith [Nat.lt_floor_add_one (X ^ (u j))]
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) two_ne_zero, Real.log_rpow hX_pos] at h2
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hlog_rat : Real.log (Real.log (b_pt (j + 1) : ℝ) / Real.log (b_pt j : ℝ)) ≤
      Δ / u j + 32 / Real.log X := by
    have hbj1_pos : 0 < b_pt (j + 1) := by omega
    have h1 : Real.log (b_pt (j + 1) : ℝ) ≤ u (j + 1) * Real.log X := by
      have := Real.log_le_log (Nat.cast_pos.mpr hbj1_pos)
        (hb_eq (j + 1) ▸ Nat.floor_le (by positivity) : (b_pt (j + 1) : ℝ) ≤ X ^ (u (j + 1)))
      rwa [Real.log_rpow hX_pos] at this
    have h2 : u j * Real.log X - 1 ≤ Real.log (b_pt j : ℝ) := by
      have hgt2 : (2 : ℝ) ≤ X ^ (u j) := by
        have : X ^ (1 / 8 : ℝ) ≤ X ^ (u j) := Real.rpow_le_rpow_of_exponent_le hX1 hj_lo
        rw [Real.rpow_def_of_pos hX_pos] at this
        linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log X * (1 / 8))]
      have hge : X ^ (u j) / 2 ≤ (b_pt j : ℝ) := by rw [hb_eq]; linarith [Nat.lt_floor_add_one (X ^ (u j))]
      have hl := Real.log_le_log (by positivity) hge
      rw [Real.log_div (by positivity) two_ne_zero, Real.log_rpow hX_pos] at hl
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      linarith
    have hlog_bj_pos : 0 < Real.log (b_pt j : ℝ) := by linarith
    have hlog_bj1_ge : Real.log (b_pt j : ℝ) ≤ Real.log (b_pt (j + 1) : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hmono_b)
    have hpos : 0 < Real.log (b_pt (j + 1) : ℝ) / Real.log (b_pt j : ℝ) :=
      div_pos (by linarith) hlog_bj_pos
    have hlog_sub := Real.log_le_sub_one_of_pos hpos
    have hnum : Real.log (b_pt (j + 1) : ℝ) - Real.log (b_pt j : ℝ) ≤ Δ * Real.log X + 1 := by
      have hduX : u (j + 1) * Real.log X - u j * Real.log X = Δ * Real.log X := by
        linear_combination hdu * Real.log X
      linarith
    have hu_pos : 0 < u j := by linarith
    have hden_pos : 0 < u j * Real.log X - 1 := by nlinarith only [hj_lo, hlogX]
    have hsub_le : Real.log (b_pt (j + 1) : ℝ) / Real.log (b_pt j : ℝ) - 1 ≤
        (Δ * Real.log X + 1) / (u j * Real.log X - 1) := by
      rw [div_sub_one hlog_bj_pos.ne']
      exact div_le_div₀ (by positivity) hnum hden_pos h2
    have hden_cmp : (Δ * Real.log X + 1) / (u j * Real.log X - 1) ≤ Δ / u j + 32 / Real.log X := by
      have h1' : (Δ * Real.log X + 1) / (u j * Real.log X - 1) - Δ / u j =
          (u j + Δ) / (u j * (u j * Real.log X - 1)) := by
        rw [div_sub_div _ _ hden_pos.ne' hu_pos.ne',
          div_eq_div_iff (mul_ne_zero hden_pos.ne' hu_pos.ne') (mul_ne_zero hu_pos.ne' hden_pos.ne')]
        ring
      have h2' : (u j + Δ) / (u j * (u j * Real.log X - 1)) ≤ 32 / Real.log X := by
        rw [div_le_div_iff₀ (mul_pos hu_pos hden_pos) hlogX_pos]
        have hu_sq : (1 / 64 : ℝ) ≤ u j * u j := by nlinarith only [hj_lo]
        have hmul_sq : (1 / 2 : ℝ) * Real.log X ≤ 32 * (u j * u j) * Real.log X := by
          nlinarith only [hu_sq, hlogX_pos]
        nlinarith only [hj_lo, hu_hi, hΔ_le, hδ_100, hlogX, hmul_sq]
      linarith only [h1', h2']
    linarith only [hlog_sub, hsub_le, hden_cmp]
  have hmain_step : (1 / (1 / 2 - δ - u (j + 1))) * (Δ / u j) ≤
      (1 + 32 * δ) * (G (u (j + 1)) - G (u j)) := by
    have hr1 : u (j + 1) / u j ≤ 1 + 8 * δ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith only [hdu, hj_lo, hΔ_le, hδ]
    have hr2 : (1 / 2 - u j) / (1 / 2 - δ - u (j + 1)) ≤ 1 + 16 * δ := by
      rw [div_le_iff₀ (by linarith)]; nlinarith only [hdu, hden_lo, hΔ_le, hδ]
    have hprod : (u (j + 1) / u j) * ((1 / 2 - u j) / (1 / 2 - δ - u (j + 1))) ≤ 1 + 32 * δ := by
      have h1 := mul_le_mul hr1 hr2 (div_nonneg (by linarith) (by linarith)) (by positivity)
      nlinarith only [h1, hδ, hδ_100]
    calc (1 / (1 / 2 - δ - u (j + 1))) * (Δ / u j)
        = ((u (j + 1) / u j) * ((1 / 2 - u j) / (1 / 2 - δ - u (j + 1)))) *
            (Δ / (u (j + 1) * (1 / 2 - u j))) := by
          field_simp [show u j ≠ 0 by linarith, show u (j + 1) ≠ 0 by linarith,
            show 1 / 2 - u j ≠ 0 by linarith, show 1 / 2 - δ - u (j + 1) ≠ 0 by linarith,
            show 1 - 2 * u j ≠ 0 by linarith, show 1 - 2 * δ - 2 * u (j + 1) ≠ 0 by linarith]
      _ ≤ (1 + 32 * δ) * (G (u (j + 1)) - G (u j)) :=
          mul_le_mul hprod hG_j (div_nonneg hΔ_pos.le (mul_nonneg (by linarith) (by linarith)))
            (by positivity)
  have herr_step : (1 / (1 / 2 - δ - u (j + 1))) * (32 / Real.log X + C_mert / Real.log (b_pt j : ℝ)) ≤
      δ / (L : ℝ) := by
    have h1 : 1 / (1 / 2 - δ - u (j + 1)) ≤ 8 := by rw [div_le_iff₀ (by linarith)]; linarith
    have h2 : C_mert / Real.log (b_pt j : ℝ) ≤ 10 * C_mert / Real.log X := by
      have := div_le_div_of_nonneg_left hCm.le (by positivity) hlog_bj_ge
      linarith [show C_mert / ((1 / 10 : ℝ) * Real.log X) = 10 * C_mert / Real.log X by ring]
    have h3 : 10 ^ 5 * (L : ℝ) * (C_mert + 1) / δ ≤ Real.log X := (le_max_right _ _).trans hlogX_max
    have h4 : (256 + 80 * C_mert) / Real.log X ≤ δ / (L : ℝ) := by
      rw [div_le_div_iff₀ hlogX_pos hL_pos]
      have h3' := (div_le_iff₀ hδ).mp h3
      nlinarith only [h3', hL_pos, hCm, hδ]
    calc (1 / (1 / 2 - δ - u (j + 1))) * (32 / Real.log X + C_mert / Real.log (b_pt j : ℝ))
        ≤ 8 * (32 / Real.log X + 10 * C_mert / Real.log X) :=
          mul_le_mul h1 (by linarith) (by positivity) (by norm_num)
      _ = (256 + 80 * C_mert) / Real.log X := by ring
      _ ≤ δ / (L : ℝ) := h4
  calc ∑ p ∈ (Finset.Ioc (b_pt j) (b_pt (j + 1))).filter Nat.Prime,
          (1 : ℝ) / (((p : ℝ) - 1) * (1 / 2 - δ - Real.log (p : ℝ) / Real.log X))
      ≤ ∑ p ∈ (Finset.Ioc (b_pt j) (b_pt (j + 1))).filter Nat.Prime,
          (1 / (1 / 2 - δ - u (j + 1))) * (1 / ((p : ℝ) - 1)) := Finset.sum_le_sum hpt
    _ = (1 / (1 / 2 - δ - u (j + 1))) * ∑ p ∈ (Finset.Ioc (b_pt j) (b_pt (j + 1))).filter Nat.Prime,
          (1 : ℝ) / ((p : ℝ) - 1) := by rw [← Finset.mul_sum]
    _ ≤ (1 / (1 / 2 - δ - u (j + 1))) *
          (Real.log (Real.log (b_pt (j + 1) : ℝ) / Real.log (b_pt j : ℝ)) +
            C_mert / Real.log (b_pt j : ℝ)) :=
          mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ (1 / (1 / 2 - δ - u (j + 1))) * (Δ / u j) +
          (1 / (1 / 2 - δ - u (j + 1))) * (32 / Real.log X + C_mert / Real.log (b_pt j : ℝ)) := by
          have hnn : 0 ≤ 1 / (1 / 2 - δ - u (j + 1)) := by positivity
          nlinarith only [hlog_rat, hnn]
    _ ≤ (1 + 32 * δ) * (G (u (j + 1)) - G (u j)) + δ / (L : ℝ) := add_le_add hmain_step herr_step

/-- Telescoping exact-antiderivative upper bound for the Term-2 prime sum:
`∑_{z₀ < p ≤ y₀} 1 / ((p - 1) * (1/2 - δ - log p / log X)) ≤ (1 + 32 * δ) * (2 * log 6) + δ`. -/
lemma chen_term2_prime_sum_upper {C_mert δ : ℝ}
    (hCm : 0 < C_mert) (hδ : 0 < δ) (hδ_100 : δ ≤ 1 / 100)
    (hMert : ∀ A B : ℕ, 3 ≤ A → A ≤ B →
      ∑ p ∈ (Finset.Ioc A B).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) - 1) ≤
        Real.log (Real.log (B : ℝ) / Real.log (A : ℝ)) + C_mert / Real.log (A : ℝ)) :
    ∀ᶠ X : ℝ in Filter.atTop,
      let z₀ := ⌊X ^ (1 / 8 : ℝ)⌋₊
      let y₀ := ⌊X ^ (1 / 3 : ℝ)⌋₊
      ∑ p ∈ (Finset.Ioc z₀ y₀).filter Nat.Prime,
        (1 : ℝ) / (((p : ℝ) - 1) * (1 / 2 - δ - Real.log (p : ℝ) / Real.log X)) ≤
        (1 + 32 * δ) * (2 * Real.log 6) + δ := by
  set L : ℕ := max 10 ⌈1 / δ⌉₊
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL_ge : 1 / δ ≤ (L : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  filter_upwards [eventually_ge_atTop (Real.exp (max 64 (10 ^ 5 * (L : ℝ) * (C_mert + 1) / δ)))] with X hXexp
  intro z₀ y₀
  have hlogX_max : max 64 (10 ^ 5 * (L : ℝ) * (C_mert + 1) / δ) ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hXexp
  have hlogX : 64 ≤ Real.log X := (le_max_left _ _).trans hlogX_max
  have hlogX_pos : 0 < Real.log X := by linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hXexp
  have hX1 : 1 ≤ X := le_trans (Real.one_le_exp (by positivity)) hXexp
  set Δ : ℝ := (1 / 3 - 1 / 8 : ℝ) / (L : ℝ)
  have hΔ_pos : 0 < Δ := by positivity
  have hΔ_le : Δ ≤ δ := by
    dsimp only [Δ]
    have h1 : (1 / 3 - 1 / 8 : ℝ) / (L : ℝ) ≤ 1 / (1 / δ) :=
      div_le_div₀ zero_le_one (by norm_num) (by positivity) hL_ge
    linarith [show 1 / (1 / δ) = δ by field_simp [hδ.ne']]
  let u (j : ℕ) : ℝ := 1 / 8 + (j : ℝ) * Δ
  let b_pt (j : ℕ) : ℕ := ⌊X ^ (u j)⌋₊
  have hb0 : b_pt 0 = z₀ := by simp [b_pt, u, z₀]
  have hbL : b_pt L = y₀ := by
    have huL : u L = 1 / 3 := by dsimp [u, Δ]; field_simp [hL_pos.ne']; ring
    dsimp [b_pt, y₀]; rw [huL]
  have hcov : (Finset.Ioc z₀ y₀).filter Nat.Prime ⊆
      (Finset.range L).biUnion fun j ↦ (Finset.Ioc (b_pt j) (b_pt (j + 1))).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpI, hpP⟩
    rcases Finset.mem_Ioc.mp hpI with ⟨hp1, hp2⟩
    have hex : ∃ j ≤ L, p ≤ b_pt j := ⟨L, le_rfl, hbL ▸ hp2⟩
    let j0 := Nat.find hex
    have hj0_spec : j0 ≤ L ∧ p ≤ b_pt j0 := Nat.find_spec hex
    have hj0_pos : 0 < j0 := by
      by_contra h0; push Not at h0
      have : j0 = 0 := by omega
      rw [this, hb0] at hj0_spec; omega
    have hprev : b_pt (j0 - 1) < p := by
      by_contra hle; push Not at hle
      exact Nat.find_min hex (show j0 - 1 < j0 by omega) ⟨by omega, hle⟩
    exact Finset.mem_biUnion.mpr ⟨j0 - 1, Finset.mem_range.mpr (by omega),
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hprev, by rw [Nat.sub_add_cancel hj0_pos]; exact hj0_spec.2⟩, hpP⟩⟩
  let G : ℝ → ℝ := fun t ↦ 2 * Real.log (t / (1 / 2 - t))
  have hG_step : ∀ j ∈ Finset.range L,
      Δ / (u (j + 1) * (1 / 2 - u j)) ≤ G (u (j + 1)) - G (u j) := fun j hj ↦ by
    have hjL : j < L := Finset.mem_range.mp hj
    have hj_lo : 1 / 8 ≤ u j := by dsimp [u]; linarith [mul_nonneg (Nat.cast_nonneg j) hΔ_pos.le]
    have hj_hi : u (j + 1) ≤ 1 / 3 := by
      dsimp [u, Δ]
      have h1 : ((j + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ L)
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (1 / 3 - 1 / 8 : ℝ) / (L : ℝ) by positivity)
      rw [mul_div_cancel₀ _ hL_pos.ne'] at h2; linarith
    have hlt : u j < u (j + 1) := by dsimp [u]; push_cast; linarith
    have hderiv : ∀ t ∈ Set.Icc (u j) (u (j + 1)),
        HasDerivAt G (1 / (t * (1 / 2 - t))) t := fun t ht ↦ by
      have ht1 : 0 < t := by linarith [ht.1]
      have ht2 : 0 < 1 / 2 - t := by linarith [ht.2]
      have hsub : HasDerivAt (fun s : ℝ ↦ 1 / 2 - s) (-1) t :=
        ((hasDerivAt_const t (1 / 2 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
      have hd1 : HasDerivAt (fun s : ℝ ↦ s / (1 / 2 - s))
          ((1 * (1 / 2 - t) - t * (-1)) / (1 / 2 - t) ^ 2) t :=
        (hasDerivAt_id' t).div hsub ht2.ne'
      have hd2 := (hd1.log (div_pos ht1 ht2).ne').const_mul 2
      convert hd2 using 1
      field_simp [ht1.ne', ht2.ne']; ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G (fun t ↦ 1 / (t * (1 / 2 - t))) hlt
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
    have hdiff : u (j + 1) - u j = Δ := by dsimp [u]; push_cast; ring
    have hc_le : c * (1 / 2 - c) ≤ u (j + 1) * (1 / 2 - u j) :=
      mul_le_mul hc.2.le (by linarith [hc.1]) (by linarith [hc.2]) (by linarith)
    have hinv : 1 / (u (j + 1) * (1 / 2 - u j)) ≤ 1 / (c * (1 / 2 - c)) :=
      one_div_le_one_div_of_le (mul_pos (by linarith [hc.1]) (by linarith [hc.2])) hc_le
    rw [hdiff] at hslope
    have hmul := mul_le_mul_of_nonneg_left hinv hΔ_pos.le
    have h2 := (eq_div_iff hΔ_pos.ne').mp hslope
    linarith [show Δ * (1 / (u (j + 1) * (1 / 2 - u j))) = Δ / (u (j + 1) * (1 / 2 - u j)) by ring,
      show Δ * (1 / (c * (1 / 2 - c))) = 1 / (c * (1 / 2 - c)) * Δ by ring]
  have htel_G : ∑ j ∈ Finset.range L, (G (u (j + 1)) - G (u j)) = 2 * Real.log 6 := by
    rw [Finset.sum_range_sub (fun j ↦ G (u j)) L]
    have hu0 : u 0 = 1 / 8 := by simp [u]
    have huL : u L = 1 / 3 := by dsimp [u, Δ]; field_simp [hL_pos.ne']; ring
    rw [hu0, huL]; dsimp only [G]
    rw [show (1 / 3 : ℝ) / (1 / 2 - 1 / 3) = 2 by norm_num,
      show (1 / 8 : ℝ) / (1 / 2 - 1 / 8) = (3 : ℝ)⁻¹ by norm_num,
      Real.log_inv, show (6 : ℝ) = 2 * 3 by norm_num,
      Real.log_mul two_ne_zero (by norm_num)]
    ring
  have hterm_nn : ∀ p ∈ (Finset.range L).biUnion
      (fun j ↦ (Finset.Ioc (b_pt j) (b_pt (j + 1))).filter Nat.Prime),
      0 ≤ (1 : ℝ) / (((p : ℝ) - 1) * (1 / 2 - δ - Real.log (p : ℝ) / Real.log X)) := fun p hp ↦ by
    rcases Finset.mem_biUnion.mp hp with ⟨j, hj, hpj⟩
    rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hpj).1 with ⟨_, hhi⟩
    have hj_hi : u (j + 1) ≤ 1 / 3 := by
      dsimp [u, Δ]
      have : ((j + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by
        exact_mod_cast (show j + 1 ≤ L by have := Finset.mem_range.mp hj; omega)
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ (1 / 3 - 1 / 8 : ℝ) / (L : ℝ) by positivity)
      rw [mul_div_cancel₀ _ hL_pos.ne'] at this; linarith
    have hp_le : (p : ℝ) ≤ X ^ (u (j + 1)) :=
      (Nat.cast_le.mpr hhi).trans (Nat.floor_le (by positivity))
    have hlog_le : Real.log (p : ℝ) / Real.log X ≤ u (j + 1) := by
      rw [div_le_iff₀ hlogX_pos]
      have h := Real.log_le_log (by exact_mod_cast (Finset.mem_filter.mp hpj).2.pos) hp_le
      rwa [Real.log_rpow hX_pos] at h
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hpj).2.two_le
    have : 0 < 1 / 2 - δ - Real.log (p : ℝ) / Real.log X := by linarith
    have : 0 < (p : ℝ) - 1 := by linarith
    positivity
  have hbucket : ∀ j ∈ Finset.range L,
      ∑ p ∈ (Finset.Ioc (b_pt j) (b_pt (j + 1))).filter Nat.Prime,
        (1 : ℝ) / (((p : ℝ) - 1) * (1 / 2 - δ - Real.log (p : ℝ) / Real.log X)) ≤
        (1 + 32 * δ) * (G (u (j + 1)) - G (u j)) + δ / (L : ℝ) := fun j hj ↦ by
    have hjL : j < L := Finset.mem_range.mp hj
    have hj_lo : 1 / 8 ≤ u j := by dsimp [u]; linarith [mul_nonneg (Nat.cast_nonneg j) hΔ_pos.le]
    have hj_hi : u (j + 1) ≤ 1 / 3 := by
      dsimp [u, Δ]
      have h1 : ((j + 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ L)
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (1 / 3 - 1 / 8 : ℝ) / (L : ℝ) by positivity)
      rw [mul_div_cancel₀ _ hL_pos.ne'] at h2; linarith
    exact chen_term2_bucket_upper hCm hδ hδ_100 hL_pos hlogX_max hX_pos hX1 hΔ_pos hΔ_le hMert
      u (fun _ ↦ rfl) b_pt (fun _ ↦ rfl) G hj_lo hj_hi (hG_step j hj)
  calc ∑ p ∈ (Finset.Ioc z₀ y₀).filter Nat.Prime,
          (1 : ℝ) / (((p : ℝ) - 1) * (1 / 2 - δ - Real.log (p : ℝ) / Real.log X))
      ≤ ∑ p ∈ ((Finset.range L).biUnion fun j ↦
          (Finset.Ioc (b_pt j) (b_pt (j + 1))).filter Nat.Prime),
          (1 : ℝ) / (((p : ℝ) - 1) * (1 / 2 - δ - Real.log (p : ℝ) / Real.log X)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov fun p hp _ ↦ hterm_nn p hp
    _ ≤ ∑ j ∈ Finset.range L, ∑ p ∈ (Finset.Ioc (b_pt j) (b_pt (j + 1))).filter Nat.Prime,
          (1 : ℝ) / (((p : ℝ) - 1) * (1 / 2 - δ - Real.log (p : ℝ) / Real.log X)) :=
        sum_biUnion_le_sum hterm_nn
    _ ≤ ∑ j ∈ Finset.range L, ((1 + 32 * δ) * (G (u (j + 1)) - G (u j)) + δ / (L : ℝ)) :=
        Finset.sum_le_sum hbucket
    _ = (1 + 32 * δ) * (2 * Real.log 6) + δ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, htel_G, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        field_simp [hL_pos.ne']

/-- Per-prime sieve + Bombieri--Vinogradov decomposition for Term 2:
for a single prime `p > z₀` (with `2 < z₀`), upper-sieve weights `w` supported on `d < D_p`
yield `|Term2_p| ≤ (li(X) / (4 * (p - 1))) * ∑ w d / φ(d) + ∑_{d ∣ oddProd z₀, d < D_p} E_π^*(X; 8*p*d)`. -/
private lemma chen_term2_per_prime_decompose {X D_p : ℝ} {z₀ p : ℕ} {w : ℕ → ℝ}
    (hX2 : 2 ≤ X) (hz₀_2 : 2 ≤ z₀) (hp : p.Prime) (hp_gt : z₀ < p)
    (hw_abs : ∀ d : ℕ, |w d| ≤ 1)
    (hw_le_D : ∀ d : ℕ, D_p ≤ (d : ℝ) → w d = 0)
    (hw_moeb : ∀ m : ℕ, (if Nat.Coprime m (oddProd z₀) then (1 : ℝ) else 0) ≤
      ∑ d ∈ (Nat.gcd m (oddProd z₀)).divisors, w d) :
    (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
      q.Prime ∧ q % 8 = 7 ∧ p ∣ (q - 1) / 2 ∧
        Nat.Coprime ((q - 1) / 2) (oddProd z₀)).card : ℝ) ≤
      (TauCeti.Real.logIntegral X / (4 * ((p : ℝ) - 1))) *
        (∑ d ∈ (oddProd z₀).divisors, w d * (1 / (d.totient : ℝ))) +
      ∑ d ∈ (oddProd z₀).divisors.filter (fun d : ℕ ↦ (d : ℝ) < D_p),
        Nat.maxPrimeCountingLiModErrorInterval X (8 * p * d) := by
  let Base := (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ q.Prime ∧ q % 8 = 7 ∧ p ∣ (q - 1) / 2
  have hcard_eq : (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
        q.Prime ∧ q % 8 = 7 ∧ p ∣ (q - 1) / 2 ∧
          Nat.Coprime ((q - 1) / 2) (oddProd z₀)).card : ℝ) =
      ∑ q ∈ Base, if Nat.Coprime ((q - 1) / 2) (oddProd z₀) then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2; ext q; simp only [Base, Finset.mem_filter]; tauto
  have hswap : (∑ q ∈ Base, ∑ d ∈ (Nat.gcd ((q - 1) / 2) (oddProd z₀)).divisors, w d) =
      ∑ d ∈ (oddProd z₀).divisors,
        w d * (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
          q.Prime ∧ q % 8 = 7 ∧ p ∣ (q - 1) / 2 ∧ d ∣ (q - 1) / 2).card : ℝ) := by
    have h1 : ∀ q ∈ Base,
        (∑ d ∈ (Nat.gcd ((q - 1) / 2) (oddProd z₀)).divisors, w d) =
          ∑ d ∈ (oddProd z₀).divisors, if d ∣ (q - 1) / 2 then w d else 0 := fun q _ ↦ by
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
    have hfeq : Base.filter (fun q ↦ d ∣ (q - 1) / 2) =
        (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦ q.Prime ∧ q % 8 = 7 ∧ p ∣ (q - 1) / 2 ∧ d ∣ (q - 1) / 2 := by
      ext q; simp only [Base, Finset.mem_filter]; tauto
    rw [hfeq]
  have hsieve_le : (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
        q.Prime ∧ q % 8 = 7 ∧ p ∣ (q - 1) / 2 ∧
          Nat.Coprime ((q - 1) / 2) (oddProd z₀)).card : ℝ) ≤
      ∑ d ∈ (oddProd z₀).divisors,
        w d * (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
          q.Prime ∧ q % 8 = 7 ∧ p ∣ (q - 1) / 2 ∧ d ∣ (q - 1) / 2).card : ℝ) := by
    rw [hcard_eq, ← hswap]
    exact Finset.sum_le_sum fun q _ ↦ hw_moeb ((q - 1) / 2)
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hp_cop_P : p.Coprime (oddProd z₀) := hp.coprime_iff_not_dvd.mpr fun h ↦ by
    have := (mem_primeFactors_oddProd.mp (Nat.mem_primeFactors.mpr ⟨hp, h, (oddProd_pos z₀).ne'⟩)).2.2
    omega
  have hper : ∀ d ∈ (oddProd z₀).divisors,
      w d * (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
        q.Prime ∧ q % 8 = 7 ∧ p ∣ (q - 1) / 2 ∧ d ∣ (q - 1) / 2).card : ℝ) -
      w d * ((TauCeti.Real.logIntegral X / (4 * ((p : ℝ) - 1))) * (1 / (d.totient : ℝ))) ≤
      if (d : ℝ) < D_p then Nat.maxPrimeCountingLiModErrorInterval X (8 * p * d) else 0 := fun d hd ↦ by
    by_cases hdD : (d : ℝ) < D_p
    · simp only [hdD, ↓reduceIte]
      have hd_dvd : d ∣ oddProd z₀ := Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hp_cop_d : p.Coprime d := hp_cop_P.coprime_dvd_right hd_dvd
      have hpd_odd : Odd (p * d) := hp_odd.mul (odd_of_dvd_oddProd hd_dvd)
      obtain ⟨a, ha_cop, h8pd_tot, ha_iff⟩ := exists_crt_mod_eight_mul_odd hpd_odd
      have hcnt : ((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
            q.Prime ∧ q % 8 = 7 ∧ p ∣ (q - 1) / 2 ∧ d ∣ (q - 1) / 2).card =
          Nat.primeCountingMod X (8 * (p * d)) (a : ℤ) := by
        rw [← card_primes_mod_eq_primeCountingMod]
        congr 1; ext q; simp only [Finset.mem_filter]
        have hdvd_mul : (p ∣ (q - 1) / 2 ∧ d ∣ (q - 1) / 2) ↔ p * d ∣ (q - 1) / 2 :=
          ⟨fun ⟨h1, h2⟩ ↦ hp_cop_d.mul_dvd_of_dvd_of_dvd h1 h2,
           fun h ↦ ⟨(dvd_mul_right p d).trans h, (dvd_mul_left d p).trans h⟩⟩
        exact ⟨fun ⟨hI, hP, h8, hpd, hdd⟩ ↦ ⟨hI, hP, (ha_iff q).mp ⟨h8, hdvd_mul.mp ⟨hpd, hdd⟩⟩⟩,
               fun ⟨hI, hP, hm⟩ ↦ let ⟨h8, hmul⟩ := (ha_iff q).mpr hm
                 let ⟨hpd, hdd⟩ := hdvd_mul.mpr hmul
                 ⟨hI, hP, h8, hpd, hdd⟩⟩
      have htot_eq : ((8 * (p * d)).totient : ℝ) = 4 * ((p : ℝ) - 1) * (d.totient : ℝ) := by
        rw [h8pd_tot, Nat.totient_mul hp_cop_d, Nat.totient_prime hp]
        push_cast [Nat.cast_sub hp.one_le]; ring
      rw [hcnt, ← mul_sub, show 8 * p * d = 8 * (p * d) by ring]
      have hrew : (TauCeti.Real.logIntegral X / (4 * ((p : ℝ) - 1))) * (1 / (d.totient : ℝ)) =
          TauCeti.Real.logIntegral X / ((8 * (p * d)).totient : ℝ) := by
        rw [htot_eq]
        have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
          have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
          linarith
        have hdt_ne : (d.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd_pos).ne'
        field_simp [hp1_pos.ne', hdt_ne]
      rw [hrew]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      have hcopZ : IsCoprime (a : ℤ) ((8 * (p * d) : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr ha_cop
      exact (mul_le_of_le_one_left (abs_nonneg _) (hw_abs d)).trans
        (Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModErrorInterval
          hX2 le_rfl (Nat.mul_pos (by decide) (Nat.mul_pos hp.pos hd_pos)) hcopZ)
    · simp only [hdD, ↓reduceIte, hw_le_D d (not_lt.mp hdD), zero_mul, sub_self, le_refl]
  have hdiff := Finset.sum_le_sum hper
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter] at hdiff
  have hmain_eq : ∑ d ∈ (oddProd z₀).divisors,
        w d * ((TauCeti.Real.logIntegral X / (4 * ((p : ℝ) - 1))) * (1 / (d.totient : ℝ))) =
      (TauCeti.Real.logIntegral X / (4 * ((p : ℝ) - 1))) *
        ∑ d ∈ (oddProd z₀).divisors, w d * (1 / (d.totient : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Injective bundling of the Term-2 Bombieri--Vinogradov moduli `8 * p * d`
for primes `p ∈ (z₀, y₀]` and `d ∣ oddProd z₀` with `d < D / p`. -/
private lemma chen_term2_rem_le {X D : ℝ} {z₀ y₀ Q : ℕ}
    (h8D_le_Q : 8 * D ≤ (Q : ℝ) + 1) :
    (∑ p ∈ (Finset.Ioc z₀ y₀).filter Nat.Prime,
      ∑ d ∈ (oddProd z₀).divisors.filter (fun d : ℕ ↦ (d : ℝ) < D / (p : ℝ)),
        Nat.maxPrimeCountingLiModErrorInterval X (8 * p * d)) ≤
      ∑ q ∈ Finset.Icc 1 Q, Nat.maxPrimeCountingLiModErrorInterval X q := by
  let P_set := (Finset.Ioc z₀ y₀).filter Nat.Prime
  let Pairs := P_set.sigma fun p ↦ (oddProd z₀).divisors.filter fun d : ℕ ↦ (d : ℝ) < D / (p : ℝ)
  have hsig : ∑ x ∈ Pairs, Nat.maxPrimeCountingLiModErrorInterval X (8 * x.1 * x.2) =
      ∑ p ∈ P_set, ∑ d ∈ (oddProd z₀).divisors.filter (fun d : ℕ ↦ (d : ℝ) < D / (p : ℝ)),
        Nat.maxPrimeCountingLiModErrorInterval X (8 * p * d) :=
    Finset.sum_sigma P_set _ _
  rw [← hsig]
  have hinj : Set.InjOn (fun x : Σ _ : ℕ, ℕ ↦ 8 * x.1 * x.2) (Pairs : Set (Σ _ : ℕ, ℕ)) := by
    intro x hx y hy hxy
    rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hx) with ⟨hxP, _⟩
    rcases Finset.mem_sigma.mp (Finset.mem_coe.mp hy) with ⟨hyP, hyD⟩
    have hp1 : x.1.Prime := (Finset.mem_filter.mp hxP).2
    have hp2 : y.1.Prime := (Finset.mem_filter.mp hyP).2
    have hgt1 : z₀ < x.1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hxP).1).1
    have hd2 : y.2 ∣ oddProd z₀ := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hyD).1
    have hmul : x.1 * x.2 = y.1 * y.2 :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 8) (by dsimp at hxy; linarith)
    have h1dvd : x.1 ∣ y.1 * y.2 := ⟨x.2, hmul.symm⟩
    have hp_eq : x.1 = y.1 := by
      rcases hp1.dvd_mul.mp h1dvd with h | h
      · exact (Nat.prime_dvd_prime_iff_eq hp1 hp2).mp h
      · exfalso
        have hmem : x.1 ∈ (oddProd z₀).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp1, h.trans hd2, (oddProd_pos z₀).ne'⟩
        have := (mem_primeFactors_oddProd.mp hmem).2.2
        omega
    have hd_eq : x.2 = y.2 := by
      rw [hp_eq] at hmul; exact Nat.eq_of_mul_eq_mul_left hp2.pos hmul
    cases x; cases y; simp only at hp_eq hd_eq; subst hp_eq; subst hd_eq; rfl
  have hsub : Pairs.image (fun x ↦ 8 * x.1 * x.2) ⊆ Finset.Icc 1 Q := fun q hq ↦ by
    rcases Finset.mem_image.mp hq with ⟨⟨p, d⟩, hpd, rfl⟩
    rcases Finset.mem_sigma.mp hpd with ⟨hpP, hdD⟩
    have hp_pos : 0 < p := (Finset.mem_filter.mp hpP).2.pos
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hdD).1
    have hd_lt : (d : ℝ) < D / (p : ℝ) := (Finset.mem_filter.mp hdD).2
    have hpd_lt : ((p : ℝ) * (d : ℝ)) < D := by
      have := (lt_div_iff₀ (Nat.cast_pos.mpr hp_pos)).mp hd_lt; linarith
    have h8pd_lt : (8 * p * d : ℕ) < Q + 1 := by
      have : ((8 * p * d : ℕ) : ℝ) < (Q : ℝ) + 1 := by push_cast; linarith
      exact_mod_cast this
    dsimp only
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos (by decide) hp_pos) hd_pos, by omega⟩
  calc ∑ x ∈ Pairs, Nat.maxPrimeCountingLiModErrorInterval X (8 * x.1 * x.2)
      = ∑ q ∈ Pairs.image (fun x ↦ 8 * x.1 * x.2),
          Nat.maxPrimeCountingLiModErrorInterval X q :=
        (Finset.sum_image (fun a ha b hb h ↦ hinj ha hb h)).symm
    _ ≤ ∑ q ∈ Finset.Icc 1 Q, Nat.maxPrimeCountingLiModErrorInterval X q :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
          Nat.maxPrimeCountingLiModErrorInterval_nonneg X _

/-- Per-prime quantitative upper bound for Term 2 combining the linear sieve and
the odd-prime Mertens density. -/
private lemma chen_term2_per_prime_bound {X C_err δ : ℝ} {z₀ y₀ p : ℕ}
    (hCerr : 0 < C_err) (hδ : 0 < δ) (hδ_200 : δ ≤ 1 / 200)
    (hX_pos : 0 < X) (hX2 : 2 ≤ X) (hlogX : 64 ≤ Real.log X)
    (hz₀_ge3 : 3 ≤ z₀) (hz₀_eq : z₀ = ⌊X ^ (1 / 8 : ℝ)⌋₊) (hy₀_eq : y₀ = ⌊X ^ (1 / 3 : ℝ)⌋₊)
    (hlogz₀_le : Real.log (z₀ : ℝ) ≤ (1 / 8 : ℝ) * Real.log X)
    (hlogz₀_ge : (1 / 8 : ℝ) * Real.log X - 1 ≤ Real.log (z₀ : ℝ))
    (hV_ub : oddDensity z₀ ≤ (cOdd / Real.log (z₀ : ℝ)) * (1 + δ))
    (hbigD : (10 ^ 5 * C_err / δ) ^ (10 : ℝ) ≤ Real.log X)
    (hX16 : (16 : ℝ) ^ (2 / δ) ≤ X)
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
      q.Prime ∧ q % 8 = 7 ∧ p ∣ (q - 1) / 2 ∧
        Nat.Coprime ((q - 1) / 2) (oddProd z₀)).card : ℝ) ≤
    (TauCeti.Real.logIntegral X / 4) * ((A_bar + 4 * δ) * (1 + δ) * (cOdd / Real.log X)) *
      ((1 : ℝ) / (((p : ℝ) - 1) * (1 / 2 - δ - Real.log (p : ℝ) / Real.log X))) +
    ∑ d ∈ (oddProd z₀).divisors.filter (fun d : ℕ ↦ (d : ℝ) < X ^ (1 / 2 - δ) / (p : ℝ)),
      Nat.maxPrimeCountingLiModErrorInterval X (8 * p * d) := by
  have hlogX_pos : 0 < Real.log X := by linarith
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := by linarith
  have hc := cOdd_pos
  have hA_pos : 0 < A_bar := by unfold A_bar; norm_num
  rcases Finset.mem_filter.mp hp with ⟨hpI, hpP⟩
  rcases Finset.mem_Ioc.mp hpI with ⟨hp_lo, hp_hi⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hpP.pos
  have hp_le : (p : ℝ) ≤ X ^ (1 / 3 : ℝ) :=
    (Nat.cast_le.mpr hp_hi).trans (hy₀_eq ▸ Nat.floor_le (by positivity))
  have hp_gt_r : X ^ (1 / 8 : ℝ) < (p : ℝ) := (Nat.floor_lt (by positivity)).mp (hz₀_eq ▸ hp_lo)
  have hlogp_le : Real.log (p : ℝ) ≤ (1 / 3 : ℝ) * Real.log X := by
    have h := Real.log_le_log hp_pos hp_le
    rwa [Real.log_rpow hX_pos] at h
  have hlogp_ge : (1 / 8 : ℝ) * Real.log X ≤ Real.log (p : ℝ) := by
    have h := Real.log_le_log (by positivity) hp_gt_r.le
    rwa [Real.log_rpow hX_pos] at h
  set D_p : ℝ := X ^ (1 / 2 - δ) / (p : ℝ)
  have hlogDp : Real.log D_p = (1 / 2 - δ - Real.log (p : ℝ) / Real.log X) * Real.log X := by
    dsimp only [D_p]
    rw [Real.log_div (by positivity) hp_pos.ne', Real.log_rpow hX_pos]
    field_simp [hlogX_pos.ne']
  have halpha_lo : 1 / 8 ≤ 1 / 2 - δ - Real.log (p : ℝ) / Real.log X := by
    have : Real.log (p : ℝ) / Real.log X ≤ 1 / 3 := (div_le_iff₀ hlogX_pos).mpr hlogp_le
    linarith
  have hlogDp_ge : (1 / 8 : ℝ) * Real.log X ≤ Real.log D_p := by
    rw [hlogDp]; nlinarith only [halpha_lo, hlogX_pos]
  have hDp_ge2 : 2 ≤ D_p := by
    have hDp_pos : 0 < D_p := by dsimp only [D_p]; positivity
    have h1 : Real.exp 1 ≤ D_p := by
      rw [← Real.exp_log hDp_pos]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_one_gt_two]
  set s_p : ℝ := Real.log D_p / Real.log (z₀ : ℝ)
  have hsp_ge1 : 1 ≤ s_p := by
    dsimp only [s_p]; rw [le_div_iff₀ hlogz₀_pos]; linarith
  have hsp_le3 : s_p ≤ 3 := by
    dsimp only [s_p]; rw [div_le_iff₀ hlogz₀_pos]
    have h1 : Real.log D_p ≤ (3 / 8 - δ) * Real.log X := by
      rw [hlogDp]
      have : 1 / 8 ≤ Real.log (p : ℝ) / Real.log X := (le_div_iff₀ hlogX_pos).mpr hlogp_ge
      nlinarith only [this, hlogX_pos]
    have h2 : 3 ≤ δ * Real.log X := by
      have hlog16 : (2 : ℝ) ≤ Real.log 16 := by
        have : Real.exp 2 ≤ 16 := by
          have h := Real.exp_one_lt_d9
          have hsq : (Real.exp 1) ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 2
          rw [← Real.exp_nat_mul] at hsq; norm_num at hsq; linarith
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) this
      have h16l := Real.log_le_log (by positivity) hX16
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 16)] at h16l
      have hmul : (2 / δ) * 2 ≤ (2 / δ) * Real.log 16 :=
        mul_le_mul_of_nonneg_left hlog16 (by positivity)
      have hδlog : 3 / δ ≤ Real.log X := by
        linarith [show (2 / δ) * 2 = 4 / δ by ring,
          show (3 : ℝ) / δ ≤ 4 / δ by exact div_le_div_of_nonneg_right (by norm_num) hδ.le]
      linarith [(div_le_iff₀ hδ).mp hδlog]
    nlinarith only [h1, h2, hlogz₀_ge]
  obtain ⟨w, hw_abs, _, hw_le_D, hw_moeb, hw_sum⟩ := hUpper z₀ D_p (by omega) hDp_ge2 hsp_ge1
  have hdec := chen_term2_per_prime_decompose hX2 (by omega) hpP hp_lo hw_abs hw_le_D hw_moeb
  have hhPlus_le : hPlus s_p ≤ 4 := by
    have hm := hPlus_antitone (a := 1) (b := s_p) (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr hsp_ge1) hsp_ge1
    have h1 : hPlus 1 = 305 / 100 := by
      unfold hPlus; simp only [show (1 : ℝ) < 3 by norm_num, ↓reduceIte]; norm_num
    linarith
  have hlogDp10 : C_err * hPlus s_p / (Real.log D_p) ^ (1 / 10 : ℝ) ≤ δ := by
    have hpow : (10 ^ 5 * C_err / δ) / 8 ≤ (Real.log D_p) ^ (1 / 10 : ℝ) := by
      have h1 := Real.rpow_le_rpow (by positivity) hbigD (by norm_num : (0 : ℝ) ≤ 1 / 10)
      rw [← Real.rpow_mul (by positivity), show (10 : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] at h1
      have h2 : ((1 / 8 : ℝ) * Real.log X) ^ (1 / 10 : ℝ) ≤ (Real.log D_p) ^ (1 / 10 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hlogDp_ge (by norm_num)
      rw [Real.mul_rpow (by norm_num) hlogX_pos.le] at h2
      have h18 : (1 / 8 : ℝ) ≤ (1 / 8 : ℝ) ^ (1 / 10 : ℝ) := by
        have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num)
          (by norm_num : (1 / 10 : ℝ) ≤ 1)
        rwa [Real.rpow_one] at h
      have h3 := mul_le_mul_of_nonneg_right h18 (Real.rpow_nonneg hlogX_pos.le (1 / 10 : ℝ))
      have h4 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1 / 8)
      linarith
    rw [div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
    have h1 : 4 * C_err ≤ δ * ((10 ^ 5 * C_err / δ) / 8) := by field_simp [hδ.ne']; linarith
    have h2 : C_err * hPlus s_p ≤ 4 * C_err := by nlinarith only [hCerr, hhPlus_le]
    nlinarith only [h1, h2, hpow, hδ]
  have hs_ub : (Fbar s_p + C_err * hPlus s_p / (Real.log D_p) ^ (1 / 10 : ℝ)) * oddDensity z₀ ≤
      ((A_bar + 4 * δ) * (1 + δ) * (cOdd / Real.log X)) /
        (1 / 2 - δ - Real.log (p : ℝ) / Real.log X) := by
    rw [Fbar_eq_A_bar_div hsp_le3]
    have h1 : (A_bar / s_p + C_err * hPlus s_p / (Real.log D_p) ^ (1 / 10 : ℝ)) * oddDensity z₀ ≤
        (A_bar / s_p + δ) * ((cOdd / Real.log (z₀ : ℝ)) * (1 + δ)) :=
      mul_le_mul (add_le_add le_rfl hlogDp10) hV_ub (oddDensity_pos z₀).le (by positivity)
    have h2 : A_bar / s_p + δ ≤ (A_bar + 4 * δ) / s_p := by
      rw [add_div]; refine add_le_add le_rfl ?_
      rw [le_div_iff₀ (by linarith)]; nlinarith only [hsp_le3, hδ]
    have h3 : ((A_bar + 4 * δ) / s_p) * ((cOdd / Real.log (z₀ : ℝ)) * (1 + δ)) =
        ((A_bar + 4 * δ) * (1 + δ) * (cOdd / Real.log X)) /
          (1 / 2 - δ - Real.log (p : ℝ) / Real.log X) := by
      dsimp only [s_p]; rw [hlogDp]
      field_simp [hlogz₀_pos.ne', hlogX_pos.ne', show 1 / 2 - δ - Real.log (p : ℝ) / Real.log X ≠ 0 by linarith]
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq h3)
  have hmain_p : (TauCeti.Real.logIntegral X / (4 * ((p : ℝ) - 1))) *
        (∑ d ∈ (oddProd z₀).divisors, w d * (1 / (d.totient : ℝ))) ≤
      (TauCeti.Real.logIntegral X / 4) * ((A_bar + 4 * δ) * (1 + δ) * (cOdd / Real.log X)) *
        ((1 : ℝ) / (((p : ℝ) - 1) * (1 / 2 - δ - Real.log (p : ℝ) / Real.log X))) := by
    have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
      linarith
    have hli_nn : 0 ≤ TauCeti.Real.logIntegral X := TauCeti.Real.logIntegral_nonneg hX2
    have hstep := mul_le_mul_of_nonneg_left (hw_sum.trans hs_ub)
      (div_nonneg hli_nn (by positivity : 0 ≤ 4 * ((p : ℝ) - 1)))
    have hrew : (TauCeti.Real.logIntegral X / (4 * ((p : ℝ) - 1))) *
          (((A_bar + 4 * δ) * (1 + δ) * (cOdd / Real.log X)) /
            (1 / 2 - δ - Real.log (p : ℝ) / Real.log X)) =
        (TauCeti.Real.logIntegral X / 4) * ((A_bar + 4 * δ) * (1 + δ) * (cOdd / Real.log X)) *
          ((1 : ℝ) / (((p : ℝ) - 1) * (1 / 2 - δ - Real.log (p : ℝ) / Real.log X))) := by
      field_simp [hp1_pos.ne', show 1 / 2 - δ - Real.log (p : ℝ) / Real.log X ≠ 0 by linarith]
    exact hstep.trans_eq hrew
  linarith

/-- **Term 2 Upper Bound**: for every `ε > 0`, eventually
`∑_{z₀ < p ≤ y₀} |{q ≤ X prime : q % 8 = 7, p ∣ (q-1)/2, ((q-1)/2, P_odd(z₀)) = 1}| ≤ (2 * A_bar * log 6 + ε) * (cOdd / 4) * X / (log X)^2`. -/
lemma chen_term2_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in Filter.atTop,
      let z₀ := ⌊X ^ (1 / 8 : ℝ)⌋₊
      let y₀ := ⌊X ^ (1 / 3 : ℝ)⌋₊
      (∑ p ∈ (Finset.Ioc z₀ y₀).filter Nat.Prime,
        (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
          q.Prime ∧ q % 8 = 7 ∧ p ∣ (q - 1) / 2 ∧
            Nat.Coprime ((q - 1) / 2) (oddProd z₀)).card : ℝ)) ≤
        (2 * A_bar * Real.log 6 + ε) * (cOdd / 4) * X / (Real.log X) ^ 2 := by
  obtain ⟨C_err, hCerr, hUpper⟩ := exists_linear_sieve_upper
  obtain ⟨C_M, hCM, hMert⟩ := exists_oddDensity_mertens
  obtain ⟨C_mp, hCmp, hMertP⟩ := exists_sum_Ioc_inv_pred_prime_mertens
  have hc := cOdd_pos
  have hA_pos : 0 < A_bar := by unfold A_bar; norm_num
  set δ : ℝ := min (1 / 200 : ℝ) (ε / (1000 * (A_bar + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_200 : δ ≤ 1 / 200 := min_le_left _ _
  have hδ_eps : δ ≤ ε / (1000 * (A_bar + 1)) := min_le_right _ _
  obtain ⟨C_bv, hCbv, hBV⟩ :=
    (Nat.elliottHalberstamAt_of_lt_half (ϑ := 1 / 2 - δ / 2) (by linarith)).sum_le_of_le_div_rpow_log
      (A := 3) (B := 0) (by norm_num) le_rfl
  have hli := TauCeti.Real.tendsto_logIntegral_mul_log_div_atTop
  have hpsum := chen_term2_prime_sum_upper hCmp hδ (by linarith) hMertP
  filter_upwards [
    hpsum,
    hli.eventually (Iio_mem_nhds (by linarith : (1 : ℝ) < 1 + δ)),
    eventually_ge_atTop (Real.exp (max 64 (max (10 ^ 6 * (C_M + C_bv + 1) / (cOdd * δ))
      ((10 ^ 5 * C_err / δ) ^ (10 : ℝ))))),
    eventually_ge_atTop ((16 : ℝ) ^ (2 / δ))] with X hpsumX hliX hXexp hX16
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
  have hz₀_ge3 : 3 ≤ z₀ := Nat.le_floor <| by
    have h1 : Real.exp 8 ≤ X ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]; exact Real.exp_le_exp.mpr (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 8 := by
      have h22 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
      rw [← Real.exp_nat_mul] at h22; norm_num at h22
      linarith [Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 8)]
    push_cast; exact h3.trans h1
  have hz₀_le : (z₀ : ℝ) ≤ X ^ (1 / 8 : ℝ) := Nat.floor_le (by positivity)
  have hz₀_r : X ^ (1 / 8 : ℝ) / 2 ≤ (z₀ : ℝ) := by
    have h2 : (2 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]
      linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log X * (1 / 8))]
    linarith [Nat.lt_floor_add_one (X ^ (1 / 8 : ℝ))]
  have hlogz₀_le : Real.log (z₀ : ℝ) ≤ (1 / 8 : ℝ) * Real.log X := by
    have h := Real.log_le_log (by positivity) hz₀_le
    rwa [Real.log_rpow hX_pos] at h
  have hlogz₀_ge : (1 / 8 : ℝ) * Real.log X - 1 ≤ Real.log (z₀ : ℝ) := by
    have h := Real.log_le_log (by positivity) hz₀_r
    rw [Real.log_div (by positivity) two_ne_zero, Real.log_rpow hX_pos] at h
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hlogz₀_pos : 0 < Real.log (z₀ : ℝ) := by linarith
  have hbig : 10 ^ 6 * (C_M + C_bv + 1) / (cOdd * δ) ≤ Real.log X :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hlogX_max)
  have hbig' := (div_le_iff₀ (mul_pos hc hδ)).mp hbig
  have hV_ub : oddDensity z₀ ≤ (cOdd / Real.log (z₀ : ℝ)) * (1 + δ) := by
    have h1 : oddDensity z₀ - cOdd / Real.log (z₀ : ℝ) ≤ C_M / (Real.log (z₀ : ℝ)) ^ 2 := by
      have h := (abs_le.mp (hMert (z₀ : ℝ) (by exact_mod_cast hz₀_ge3))).2
      rwa [Nat.floor_natCast] at h
    have hlogz₀_big : (1 / 10 : ℝ) * Real.log X ≤ Real.log (z₀ : ℝ) := by linarith
    have h2 : C_M / (Real.log (z₀ : ℝ)) ^ 2 ≤ δ * (cOdd / Real.log (z₀ : ℝ)) := by
      rw [show δ * (cOdd / Real.log (z₀ : ℝ)) = (δ * cOdd * Real.log (z₀ : ℝ)) / (Real.log (z₀ : ℝ)) ^ 2 by
        field_simp [hlogz₀_pos.ne']]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have hcd : 0 < cOdd * δ := mul_pos hc hδ
      have hmul := mul_le_mul_of_nonneg_right hlogz₀_big hcd.le
      linarith only [hbig', hmul, hCM, hCbv]
    linarith
  have hli_ub : TauCeti.Real.logIntegral X ≤ (1 + δ) * X / Real.log X := by
    have h1 := (div_lt_iff₀ hX_pos).mp hliX
    rw [le_div_iff₀ hlogX_pos]; linarith
  set D : ℝ := X ^ (1 / 2 - δ)
  set Q : ℕ := ⌊X ^ (1 / 2 - δ / 2)⌋₊
  have h8D_le_Q : 8 * D ≤ (Q : ℝ) + 1 := by
    have h8 : (8 : ℝ) ≤ X ^ (δ / 2) := by
      have h16 := Real.rpow_le_rpow (by positivity) hX16 (by positivity : 0 ≤ δ / 2)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16),
        show (2 / δ) * (δ / 2) = 1 by field_simp [hδ.ne'], Real.rpow_one] at h16
      linarith
    have h1 := mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hX_pos.le (1 / 2 - δ))
    rw [← Real.rpow_add hX_pos, show δ / 2 + (1 / 2 - δ) = 1 / 2 - δ / 2 by ring] at h1
    linarith [Nat.lt_floor_add_one (X ^ (1 / 2 - δ / 2))]
  -- Per-prime bound:
  have hbigD : (10 ^ 5 * C_err / δ) ^ (10 : ℝ) ≤ Real.log X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hlogX_max)
  have hper_p : ∀ p ∈ (Finset.Ioc z₀ y₀).filter Nat.Prime,
      (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
        q.Prime ∧ q % 8 = 7 ∧ p ∣ (q - 1) / 2 ∧
          Nat.Coprime ((q - 1) / 2) (oddProd z₀)).card : ℝ) ≤
      (TauCeti.Real.logIntegral X / 4) * ((A_bar + 4 * δ) * (1 + δ) * (cOdd / Real.log X)) *
        ((1 : ℝ) / (((p : ℝ) - 1) * (1 / 2 - δ - Real.log (p : ℝ) / Real.log X))) +
      ∑ d ∈ (oddProd z₀).divisors.filter (fun d : ℕ ↦ (d : ℝ) < D / (p : ℝ)),
        Nat.maxPrimeCountingLiModErrorInterval X (8 * p * d) := fun p hp ↦
    chen_term2_per_prime_bound hCerr hδ hδ_200 hX_pos hX2 hlogX hz₀_ge3 rfl rfl
      hlogz₀_le hlogz₀_ge hV_ub hbigD hX16 hUpper hp
  -- Sum over `p ∈ (z₀, y₀]` prime:
  have hsum_all := Finset.sum_le_sum hper_p
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_all
  let P_set := (Finset.Ioc z₀ y₀).filter Nat.Prime
  have hrem_le : (∑ p ∈ P_set, ∑ d ∈ (oddProd z₀).divisors.filter (fun d : ℕ ↦ (d : ℝ) < D / (p : ℝ)),
        Nat.maxPrimeCountingLiModErrorInterval X (8 * p * d)) ≤
      ∑ q ∈ Finset.Icc 1 Q, Nat.maxPrimeCountingLiModErrorInterval X q :=
    chen_term2_rem_le h8D_le_Q
  -- Combine main term + BV remainder:
  have hmain_ub : (TauCeti.Real.logIntegral X / 4) * ((A_bar + 4 * δ) * (1 + δ) * (cOdd / Real.log X)) *
        (∑ p ∈ P_set, (1 : ℝ) / (((p : ℝ) - 1) * (1 / 2 - δ - Real.log (p : ℝ) / Real.log X))) ≤
      (2 * A_bar * Real.log 6 + ε / 2) * (cOdd / 4) * X / (Real.log X) ^ 2 := by
    have hsum_nn : 0 ≤ ∑ p ∈ P_set,
        (1 : ℝ) / (((p : ℝ) - 1) * (1 / 2 - δ - Real.log (p : ℝ) / Real.log X)) :=
      Finset.sum_nonneg fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hpI, hpP⟩
        have hp_le : (p : ℝ) ≤ X ^ (1 / 3 : ℝ) :=
          (Nat.cast_le.mpr (Finset.mem_Ioc.mp hpI).2).trans (Nat.floor_le (by positivity))
        have hlogp : Real.log (p : ℝ) / Real.log X ≤ 1 / 3 := by
          rw [div_le_iff₀ hlogX_pos]
          have h := Real.log_le_log (Nat.cast_pos.mpr hpP.pos) hp_le
          rwa [Real.log_rpow hX_pos] at h
        have : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
        have : 0 < 1 / 2 - δ - Real.log (p : ℝ) / Real.log X := by linarith
        have : 0 < (p : ℝ) - 1 := by linarith
        positivity
    have hstep1 : (TauCeti.Real.logIntegral X / 4) * ((A_bar + 4 * δ) * (1 + δ) * (cOdd / Real.log X)) *
          (∑ p ∈ P_set, (1 : ℝ) / (((p : ℝ) - 1) * (1 / 2 - δ - Real.log (p : ℝ) / Real.log X))) ≤
        (((1 + δ) * X / (4 * Real.log X)) * ((A_bar + 4 * δ) * (1 + δ) * (cOdd / Real.log X))) *
          ((1 + 32 * δ) * (2 * Real.log 6) + δ) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right
          (by linarith [div_le_div_of_nonneg_right hli_ub zero_le_two,
            show (1 + δ) * X / (4 * Real.log X) = ((1 + δ) * X / Real.log X) / 4 by ring])
          (by positivity))
        hpsumX hsum_nn (by positivity)
    have hcoeff : (1 + δ) * (1 + δ) * (A_bar + 4 * δ) * ((1 + 32 * δ) * (2 * Real.log 6) + δ) ≤
        2 * A_bar * Real.log 6 + ε / 2 := by
      have hlog6_pos : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
      have hlog6_ub : Real.log 6 ≤ 2 := log_six_le.trans (by norm_num)
      have h1d2 : (1 + δ) * (1 + δ) ≤ 1 + 3 * δ := by nlinarith only [hδ, hδ_200]
      have hA1 : (1 + δ) * (1 + δ) * (A_bar + 4 * δ) ≤ A_bar + (3 * A_bar + 5) * δ := by
        have h1 := mul_le_mul_of_nonneg_right h1d2 (by positivity : 0 ≤ A_bar + 4 * δ)
        nlinarith only [h1, hA_pos, hδ, hδ_200]
      have hB1 : (1 + 32 * δ) * (2 * Real.log 6) + δ ≤ 2 * Real.log 6 + 130 * δ := by
        nlinarith only [hlog6_pos, hlog6_ub, hδ]
      have hprod := mul_le_mul hA1 hB1 (by positivity) (by positivity)
      have hcross : (A_bar + (3 * A_bar + 5) * δ) * (2 * Real.log 6 + 130 * δ) ≤
          2 * A_bar * Real.log 6 + 400 * (A_bar + 1) * δ := by
        have h1 : (3 * A_bar + 5) * δ * (2 * Real.log 6) ≤ (12 * A_bar + 20) * δ := by
          have : 0 ≤ (3 * A_bar + 5) * δ := by positivity
          nlinarith only [this, hlog6_ub]
        have h2 : (3 * A_bar + 5) * δ * (130 * δ) ≤ (3 * A_bar + 5) * δ := by
          have : 130 * δ ≤ 1 := by linarith
          have : 0 ≤ (3 * A_bar + 5) * δ := by positivity
          nlinarith only [this, ‹130 * δ ≤ 1›]
        nlinarith only [h1, h2, hA_pos, hδ]
      have hde : 400 * (A_bar + 1) * δ ≤ ε / 2 := by
        have := (le_div_iff₀ (by positivity : 0 < 1000 * (A_bar + 1))).mp hδ_eps
        nlinarith only [this, hA_pos, hδ]
      linarith
    have hrew : (((1 + δ) * X / (4 * Real.log X)) * ((A_bar + 4 * δ) * (1 + δ) * (cOdd / Real.log X))) *
          ((1 + 32 * δ) * (2 * Real.log 6) + δ) =
        ((1 + δ) * (1 + δ) * (A_bar + 4 * δ) * ((1 + 32 * δ) * (2 * Real.log 6) + δ)) *
          ((cOdd / 4) * X / (Real.log X) ^ 2) := by ring
    calc _ ≤ _ := hstep1
      _ = _ := hrew
      _ ≤ (2 * A_bar * Real.log 6 + ε / 2) * ((cOdd / 4) * X / (Real.log X) ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (2 * A_bar * Real.log 6 + ε / 2) * (cOdd / 4) * X / (Real.log X) ^ 2 := by ring
  have hbv_ub : ∑ q ∈ Finset.Icc 1 Q, Nat.maxPrimeCountingLiModErrorInterval X q ≤
      (ε / 2) * (cOdd / 4) * X / (Real.log X) ^ 2 := by
    have hbvX := hBV X hX2 (X ^ (1 / 2 - δ / 2)) (by simp [Real.rpow_zero])
    have hpow3 : (Real.log X) ^ (3 : ℝ) = (Real.log X) ^ 2 * Real.log X := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    have hle : C_bv * X / (Real.log X) ^ (3 : ℝ) ≤ (ε / 2) * (cOdd / 4) * X / (Real.log X) ^ 2 := by
      rw [hpow3, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : C_bv ≤ (ε / 2) * (cOdd / 4) * Real.log X := by
        have hδe : δ ≤ ε / 1000 := hδ_eps.trans (div_le_div_of_nonneg_left hε.le (by norm_num) (by linarith))
        have hcd : cOdd * δ * Real.log X ≤ cOdd * (ε / 1000) * Real.log X := by
          have h := mul_le_mul_of_nonneg_left hδe (mul_pos hc hlogX_pos).le
          linarith
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ X * (Real.log X) ^ 2 by positivity)
      linarith [show X * (Real.log X) ^ 2 * C_bv = C_bv * X * (Real.log X) ^ 2 by ring,
        show X * (Real.log X) ^ 2 * ((ε / 2) * (cOdd / 4) * Real.log X) =
          (ε / 2) * (cOdd / 4) * X * ((Real.log X) ^ 2 * Real.log X) by ring]
    exact hbvX.trans hle
  linarith [show (2 * A_bar * Real.log 6 + ε / 2) * (cOdd / 4) * X / (Real.log X) ^ 2 +
    (ε / 2) * (cOdd / 4) * X / (Real.log X) ^ 2 =
    (2 * A_bar * Real.log 6 + ε) * (cOdd / 4) * X / (Real.log X) ^ 2 by ring]

/-! ### 4. Chen Weighting Inequality and `chen_primes_mod_eight_lower` -/

/-- Exact Chen weighting inequality for `q ∈ Term1`:
if `m = (q - 1) / 2` is squarefree with `ω(m) ≥ 3`, all prime factors `> z₀`, and `m < (y₀ + 1)^3`,
then `1 ≤ (1 / 2) * |{p ∈ (z₀, y₀] prime : p ∣ m}| + (1 / 2) * 1_{m ∈ chenTripleSet z₀ y₀ N}`. -/
lemma chen_weight_of_three_primeFactors {z₀ y₀ N m : ℕ}
    (hm_pos : 0 < m) (hm_le : m ≤ N) (hsq : Squarefree m)
    (hrough : ∀ r : ℕ, r.Prime → r ∣ m → z₀ < r)
    (hcube : m < (y₀ + 1) ^ 3)
    (h3 : 3 ≤ m.primeFactors.card) :
    (1 : ℝ) ≤
      (1 / 2 : ℝ) * (((Finset.Ioc z₀ y₀).filter fun p : ℕ ↦ p.Prime ∧ p ∣ m).card : ℝ) +
      (1 / 2 : ℝ) * (if m ∈ chenTripleSet z₀ y₀ N then (1 : ℝ) else 0) := by
  let S_small := m.primeFactors.filter (· ≤ y₀)
  let S_big := m.primeFactors.filter (y₀ < ·)
  have hpart : S_small.card + S_big.card = m.primeFactors.card := by
    have h := Finset.card_filter_add_card_filter_not (s := m.primeFactors) (p := fun r ↦ r ≤ y₀)
    have hbig : m.primeFactors.filter (fun r ↦ ¬ r ≤ y₀) = S_big := by
      ext r; simp [S_big]
    rwa [hbig] at h
  have hbig_le2 : S_big.card ≤ 2 := by
    by_contra hgt; push Not at hgt
    have hprod_ge : (y₀ + 1) ^ S_big.card ≤ ∏ r ∈ S_big, r := by
      calc (y₀ + 1) ^ S_big.card = ∏ _r ∈ S_big, (y₀ + 1) := by rw [Finset.prod_const]
        _ ≤ ∏ r ∈ S_big, r := Finset.prod_le_prod fun r hr ↦ by
            have := (Finset.mem_filter.mp hr).2; omega
    have hprod_dvd : (∏ r ∈ S_big, r) ∣ m :=
      (Finset.prod_dvd_prod_of_subset S_big m.primeFactors id (Finset.filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd m)
    have hprod_le : ∏ r ∈ S_big, r ≤ m := Nat.le_of_dvd hm_pos hprod_dvd
    have hpow3 : (y₀ + 1) ^ 3 ≤ (y₀ + 1) ^ S_big.card :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hsmall_sub : S_small ⊆ (Finset.Ioc z₀ y₀).filter fun p : ℕ ↦ p.Prime ∧ p ∣ m := fun p hp ↦ by
    rcases Finset.mem_filter.mp hp with ⟨hpM, hpy⟩
    have hpP := Nat.prime_of_mem_primeFactors hpM
    have hpd := Nat.dvd_of_mem_primeFactors hpM
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hrough p hpP hpd, hpy⟩, hpP, hpd⟩
  by_cases h2 : 2 ≤ S_small.card
  · have hcard2 : (2 : ℝ) ≤ (((Finset.Ioc z₀ y₀).filter fun p : ℕ ↦ p.Prime ∧ p ∣ m).card : ℝ) := by
      exact_mod_cast h2.trans (Finset.card_le_card hsmall_sub)
    have h0 : (0 : ℝ) ≤ if m ∈ chenTripleSet z₀ y₀ N then 1 else 0 := by split_ifs <;> norm_num
    linarith
  · have hs1 : S_small.card = 1 := by omega
    have hb2 : S_big.card = 2 := by omega
    obtain ⟨p₁, hp1_eq⟩ := Finset.card_eq_one.mp hs1
    obtain ⟨a, b, hab_ne, hbig_eq⟩ := Finset.card_eq_two.mp hb2
    set p₂ := min a b
    set p₃ := max a b
    have hp23_lt : p₂ < p₃ := by
      dsimp only [p₂, p₃]
      rcases lt_or_gt_of_ne hab_ne with h | h
      · simp [min_eq_left h.le, max_eq_right h.le, h]
      · simp [min_eq_right h.le, max_eq_left h.le, h]
    have hbig_eq' : S_big = {p₂, p₃} := by
      rw [hbig_eq]; dsimp only [p₂, p₃]
      rcases le_total a b with h | h
      · simp [min_eq_left h, max_eq_right h]
      · simp [min_eq_right h, max_eq_left h, Finset.pair_comm]
    have hp₁_mem : p₁ ∈ S_small := hp1_eq ▸ Finset.mem_singleton_self p₁
    have hp₂_mem : p₂ ∈ S_big := hbig_eq' ▸ Finset.mem_insert_self p₂ {p₃}
    have hp₃_mem : p₃ ∈ S_big := hbig_eq' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₃)
    have hp₁P := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp₁_mem).1
    have hp₂P := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp₂_mem).1
    have hp₃P := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp₃_mem).1
    have hp₁_lo : z₀ < p₁ := hrough p₁ hp₁P (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp₁_mem).1)
    have hp₁_hi : p₁ ≤ y₀ := (Finset.mem_filter.mp hp₁_mem).2
    have hp₂_lo : y₀ < p₂ := (Finset.mem_filter.mp hp₂_mem).2
    have hdisj : Disjoint S_small S_big := Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : m.primeFactors = S_small ∪ S_big := by
      ext r; simp only [Finset.mem_union, S_small, S_big, Finset.mem_filter]
      by_cases hr : r ≤ y₀
      · simp [hr, not_lt.mpr hr]
      · simp [hr, not_le.mp hr]
    have hm_eq : m = p₁ * p₂ * p₃ := by
      have hprod := Nat.prod_primeFactors_of_squarefree hsq
      rw [hunion, Finset.prod_union hdisj, hp1_eq, hbig_eq', Finset.prod_singleton,
        Finset.prod_pair hp23_lt.ne] at hprod
      linarith [show p₁ * (p₂ * p₃) = p₁ * p₂ * p₃ by ring]
    have hmem_tri : m ∈ chenTripleSet z₀ y₀ N :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩,
        ⟨p₁, p₂, p₃, hp₁P, hp₂P, hp₃P, hp₁_lo, hp₁_hi, hp₂_lo, hp23_lt, hm_eq⟩⟩
    have hcard1 : (1 : ℝ) ≤ (((Finset.Ioc z₀ y₀).filter fun p : ℕ ↦ p.Prime ∧ p ∣ m).card : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ S_small.card).trans (Finset.card_le_card hsmall_sub)
    simp only [hmem_tri, ↓reduceIte]
    linarith

/-- **Unconditional Chen `u = 8` Prime Supply for `q ≡ 7 (mod 8)`**:
there exists `c > 0` such that eventually for large `X`, at least `c * X / (Real.log X) ^ 2`
primes `q ≤ X` with `q ≡ 7 (mod 8)` have `m = (q - 1) / 2` squarefree, `ω(m) ≤ 2`, and
all prime factors `> ⌊X ^ (1 / 8)⌋₊`. -/
theorem chen_primes_mod_eight_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in Filter.atTop,
      let z₀ := ⌊X ^ (1 / 8 : ℝ)⌋₊
      c * X / (Real.log X) ^ 2 ≤
        (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
          q.Prime ∧ q % 8 = 7 ∧ Squarefree ((q - 1) / 2) ∧
          ((q - 1) / 2).primeFactors.card ≤ 2 ∧
          (∀ r : ℕ, r.Prime → r ∣ (q - 1) / 2 → z₀ < r)).card : ℝ) := by
  have hc := cOdd_pos
  refine ⟨(1 / 200 : ℝ) * (cOdd / 4), by positivity, ?_⟩
  have hT1 := chen_term1_lower (ε := 1 / 1000) (by norm_num)
  have hT2 := chen_term2_upper (ε := 1 / 1000) (by norm_num)
  have hT3 := chen_term3_upper (ε := 1 / 1000) (by norm_num)
  have hlog2_pow : Tendsto (fun X : ℝ ↦ (Real.log X) ^ 2 / X ^ (1 / 8 : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 8)).tendsto_div_nhds_zero
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X _
    simp
  filter_upwards [hT1, hT2, hT3,
    eventually_ge_atTop (Real.exp 64),
    hlog2_pow.eventually (eventually_lt_nhds (by positivity : 0 < (1 / 2000 : ℝ) * (cOdd / 4)))] with
      X hT1X hT2X hT3X hXexp hnsq_decay
  intro z₀
  set y₀ : ℕ := ⌊X ^ (1 / 3 : ℝ)⌋₊
  set N : ℕ := ⌊(X - 1) / 2⌋₊
  have hlogX : 64 ≤ Real.log X := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 64) hXexp
  have hX_pos : 0 < X := (Real.exp_pos 64).trans_le hXexp
  have hX1 : 1 ≤ X := (Real.one_le_exp (by norm_num)).trans hXexp
  have hz₀_ge3 : 3 ≤ z₀ := Nat.le_floor <| by
    have h1 : Real.exp 8 ≤ X ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]; exact Real.exp_le_exp.mpr (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 8 := by
      have h22 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
      rw [← Real.exp_nat_mul] at h22; norm_num at h22
      linarith [Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 8)]
    push_cast; exact h3.trans h1
  have hz₀_r : X ^ (1 / 8 : ℝ) / 2 ≤ (z₀ : ℝ) := by
    have h2 : (2 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]
      linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log X * (1 / 8))]
    linarith [Nat.lt_floor_add_one (X ^ (1 / 8 : ℝ))]
  have hzy : z₀ ≤ y₀ := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  -- Partition `S₁` into `Good`, `NonSq`, and `SqBig`:
  let S₁ := (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
    q.Prime ∧ q % 8 = 7 ∧ Nat.Coprime ((q - 1) / 2) (oddProd z₀)
  let Good := S₁.filter fun q ↦ Squarefree ((q - 1) / 2) ∧ ((q - 1) / 2).primeFactors.card ≤ 2
  let NonSq := S₁.filter fun q ↦ ¬ Squarefree ((q - 1) / 2)
  let SqBig := S₁.filter fun q ↦ Squarefree ((q - 1) / 2) ∧ 3 ≤ ((q - 1) / 2).primeFactors.card
  have hS1_rough : ∀ q ∈ S₁, ∀ r : ℕ, r.Prime → r ∣ (q - 1) / 2 → z₀ < r := fun q hq r hr hrd ↦ by
    rcases Finset.mem_filter.mp hq with ⟨_, _, hq8, hcop⟩
    have hr_ne2 : r ≠ 2 := by
      rintro rfl; have : 2 ∣ (q - 1) / 2 := hrd; omega
    by_contra hle; push Not at hle
    have hmem : r ∈ (oddProd z₀).primeFactors :=
      mem_primeFactors_oddProd.mpr ⟨hr, by have := hr.two_le; omega, hle⟩
    exact hr.ne_one (Nat.eq_one_of_dvd_coprimes hcop hrd (Nat.dvd_of_mem_primeFactors hmem))
  have hGood_sub : Good ⊆ (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
      q.Prime ∧ q % 8 = 7 ∧ Squarefree ((q - 1) / 2) ∧
      ((q - 1) / 2).primeFactors.card ≤ 2 ∧
      (∀ r : ℕ, r.Prime → r ∣ (q - 1) / 2 → z₀ < r) := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨hq1, hsq, h2⟩
    rcases Finset.mem_filter.mp hq1 with ⟨hqI, hqP, hq8, _⟩
    exact Finset.mem_filter.mpr ⟨hqI, hqP, hq8, hsq, h2, hS1_rough q hq1⟩
  have hS1_part : (S₁.card : ℝ) ≤ (Good.card : ℝ) + (NonSq.card : ℝ) + (SqBig.card : ℝ) := by
    have hsub : S₁ ⊆ Good ∪ NonSq ∪ SqBig := fun q hq ↦ by
      simp only [Finset.mem_union, Good, NonSq, SqBig, Finset.mem_filter]
      by_cases hsq : Squarefree ((q - 1) / 2)
      · by_cases h2 : ((q - 1) / 2).primeFactors.card ≤ 2
        · exact Or.inl (Or.inl ⟨hq, hsq, h2⟩)
        · exact Or.inr ⟨hq, hsq, by omega⟩
      · exact Or.inl (Or.inr ⟨hq, hsq⟩)
    have hle := (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast hle
  -- Bound `NonSq.card ≤ X / z₀ ≤ (1 / 1000) * (cOdd / 4) * X / (log X)^2`:
  have hNonSq_le : (NonSq.card : ℝ) ≤ (1 / 1000 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 := by
    have hsub : NonSq ⊆ (Finset.Icc (z₀ + 1) ⌊X⌋₊).biUnion fun l ↦
        (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ 2 ≤ q ∧ l ^ 2 ∣ q - 1 := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hq1, hnsq⟩
      rcases Finset.mem_filter.mp hq1 with ⟨hqI, hqP, hq8, _⟩
      have hex : ∃ l : ℕ, l.Prime ∧ l * l ∣ (q - 1) / 2 := by
        by_contra hno; push Not at hno
        exact hnsq (Nat.squarefree_iff_prime_squarefree.mpr fun p hp hd ↦ hno p hp hd)
      rcases hex with ⟨l, hlP, hll⟩
      have hlb : z₀ < l := hS1_rough q hq1 l hlP ((dvd_mul_right l l).trans hll)
      have hl2 : l ^ 2 ∣ q - 1 := by
        rw [sq]; exact hll.trans (Nat.div_dvd_of_dvd (by omega : 2 ∣ q - 1))
      have hl_le : l ≤ ⌊X⌋₊ := by
        have hqle : q ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hqI).2
        have h1 : l ≤ q - 1 := Nat.le_of_dvd (by have := hqP.two_le; omega)
          ((dvd_pow_self l (by decide)).trans hl2)
        omega
      exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_Icc.mpr ⟨by omega, hl_le⟩,
        Finset.mem_filter.mpr ⟨hqI, hqP.two_le, hl2⟩⟩
    have hcard : (NonSq.card : ℝ) ≤ X / (z₀ : ℝ) := by
      calc (NonSq.card : ℝ)
          ≤ (((Finset.Icc (z₀ + 1) ⌊X⌋₊).biUnion fun l ↦
              (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ 2 ≤ q ∧ l ^ 2 ∣ q - 1).card : ℝ) :=
            Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ ≤ ∑ l ∈ Finset.Icc (z₀ + 1) ⌊X⌋₊,
              (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ 2 ≤ q ∧ l ^ 2 ∣ q - 1).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ l ∈ Finset.Icc (z₀ + 1) ⌊X⌋₊, X / ((l : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            have hl1 : 1 ≤ l ^ 2 := one_le_pow₀ (by have := (Finset.mem_Icc.mp hl).1; omega)
            have h1 := Nat.cast_le (α := ℝ).mpr (card_dvd_sub_one_le hl1 ⌊X⌋₊)
            have h2 : ((⌊X⌋₊ / l ^ 2 : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ) / ((l ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
            have h3 : (⌊X⌋₊ : ℝ) / ((l ^ 2 : ℕ) : ℝ) ≤ X / ((l ^ 2 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right (Nat.floor_le hX_pos.le) (by positivity)
            simpa only [Nat.cast_pow] using h1.trans (h2.trans h3)
        _ = X * ∑ l ∈ Finset.Icc (z₀ + 1) ⌊X⌋₊, (1 : ℝ) / ((l : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ X * (1 / (z₀ : ℝ)) := mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le (by omega)) hX_pos.le
        _ = X / (z₀ : ℝ) := by ring
    have hstep2 : X / (z₀ : ℝ) ≤ 2 * X / X ^ (1 / 8 : ℝ) := by
      have h1 := div_le_div_of_nonneg_left hX_pos.le (by positivity) hz₀_r
      linarith [show X / (X ^ (1 / 8 : ℝ) / 2) = 2 * X / X ^ (1 / 8 : ℝ) by ring]
    have hstep3 : 2 * X / X ^ (1 / 8 : ℝ) ≤ (1 / 1000 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 := by
      have h1 := (div_lt_iff₀ (Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ))).mp hnsq_decay
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ)) (by positivity)]
      have h2 := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ 2 * X by positivity)
      linarith [show 2 * X * (Real.log X) ^ 2 = 2 * X * (Real.log X) ^ 2 by ring,
        show 2 * X * ((1 / 2000 : ℝ) * (cOdd / 4) * X ^ (1 / 8 : ℝ)) =
          (1 / 1000 : ℝ) * (cOdd / 4) * X * X ^ (1 / 8 : ℝ) by ring]
    exact hcard.trans (hstep2.trans hstep3)
  -- Bound `SqBig.card ≤ (1 / 2) * Term 2 + (1 / 2) * Term 3`:
  have hSqBig_le : (SqBig.card : ℝ) ≤
      (1 / 2 : ℝ) * (∑ p ∈ (Finset.Ioc z₀ y₀).filter Nat.Prime,
        (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
          q.Prime ∧ q % 8 = 7 ∧ p ∣ (q - 1) / 2 ∧
            Nat.Coprime ((q - 1) / 2) (oddProd z₀)).card : ℝ)) +
      (1 / 2 : ℝ) * (((chenTripleSet z₀ y₀ N).filter fun m ↦ m % 4 = 3 ∧ (2 * m + 1).Prime).card : ℝ) := by
    have hpt : ∀ q ∈ SqBig,
        (1 : ℝ) ≤
          (1 / 2 : ℝ) * (((Finset.Ioc z₀ y₀).filter fun p : ℕ ↦ p.Prime ∧ p ∣ (q - 1) / 2).card : ℝ) +
          (1 / 2 : ℝ) * (if (q - 1) / 2 ∈ chenTripleSet z₀ y₀ N then (1 : ℝ) else 0) := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hq1, hsq, h3⟩
      rcases Finset.mem_filter.mp hq1 with ⟨hqI, hqP, hq8, _⟩
      have hq_le : (q : ℝ) ≤ X := (Nat.cast_le.mpr (Finset.mem_Icc.mp hqI).2).trans (Nat.floor_le hX_pos.le)
      have hm_le : (q - 1) / 2 ≤ N := Nat.le_floor <| by
        have h1 : (((q - 1) / 2 : ℕ) : ℝ) ≤ ((q : ℝ) - 1) / 2 := by
          have : 2 * ((q - 1) / 2) ≤ q - 1 := Nat.mul_div_le (q - 1) 2
          have h2 : (2 : ℝ) * (((q - 1) / 2 : ℕ) : ℝ) ≤ (q : ℝ) - 1 := by
            have hq1 : 1 ≤ q := hqP.one_le
            have hcast : ((2 * ((q - 1) / 2) + 1 : ℕ) : ℝ) ≤ (q : ℝ) :=
              Nat.cast_le.mpr (by omega)
            push_cast at hcast; linarith
          linarith
        linarith
      have hcube : (q - 1) / 2 < (y₀ + 1) ^ 3 := by
        have hy : X ^ (1 / 3 : ℝ) < (y₀ : ℝ) + 1 := Nat.lt_floor_add_one _
        have hpow : X < ((y₀ : ℝ) + 1) ^ 3 := by
          have h1 := pow_lt_pow_left₀ hy (by positivity) (by decide : 3 ≠ 0)
          rwa [← Real.rpow_natCast (X ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hX_pos.le,
            show (1 / 3 : ℝ) * (3 : ℕ) = 1 by norm_num, Real.rpow_one] at h1
        have hm_lt : (((q - 1) / 2 : ℕ) : ℝ) < ((y₀ + 1 : ℕ) : ℝ) ^ 3 := by
          have : (((q - 1) / 2 : ℕ) : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (by omega)
          push_cast; linarith
        exact_mod_cast hm_lt
      exact chen_weight_of_three_primeFactors (by omega) hm_le hsq (hS1_rough q hq1) hcube h3
    have hsum1 := Finset.sum_le_sum hpt
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum] at hsum1
    have hpart2 : (∑ q ∈ SqBig, (((Finset.Ioc z₀ y₀).filter fun p : ℕ ↦ p.Prime ∧ p ∣ (q - 1) / 2).card : ℝ)) ≤
        ∑ p ∈ (Finset.Ioc z₀ y₀).filter Nat.Prime,
          (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
            q.Prime ∧ q % 8 = 7 ∧ p ∣ (q - 1) / 2 ∧
              Nat.Coprime ((q - 1) / 2) (oddProd z₀)).card : ℝ) := by
      have hrew : ∀ q ∈ SqBig,
          (((Finset.Ioc z₀ y₀).filter fun p : ℕ ↦ p.Prime ∧ p ∣ (q - 1) / 2).card : ℝ) =
            ∑ p ∈ (Finset.Ioc z₀ y₀).filter Nat.Prime, if p ∣ (q - 1) / 2 then (1 : ℝ) else 0 := fun q _ ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 2; ext p; simp only [Finset.mem_filter]; tauto
      rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      refine Nat.cast_le.mpr (Finset.card_le_card fun q hq ↦ ?_)
      rcases Finset.mem_filter.mp hq with ⟨hqSq, hpd⟩
      rcases Finset.mem_filter.mp (Finset.mem_filter.mp hqSq).1 with ⟨hqI, hqP, hq8, hcop⟩
      exact Finset.mem_filter.mpr ⟨hqI, hqP, hq8, hpd, hcop⟩
    have hpart3 : (∑ q ∈ SqBig, if (q - 1) / 2 ∈ chenTripleSet z₀ y₀ N then (1 : ℝ) else 0) ≤
        (((chenTripleSet z₀ y₀ N).filter fun m ↦ m % 4 = 3 ∧ (2 * m + 1).Prime).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      let S3 := SqBig.filter fun q ↦ (q - 1) / 2 ∈ chenTripleSet z₀ y₀ N
      have hinj : Set.InjOn (fun q ↦ (q - 1) / 2) (S3 : Set ℕ) := fun a ha b hb hab ↦ by
        have ha8 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).1).1).2.2.1
        have hb8 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).1).1).2.2.1
        dsimp at hab; omega
      have hsub : S3.image (fun q ↦ (q - 1) / 2) ⊆
          (chenTripleSet z₀ y₀ N).filter fun m ↦ m % 4 = 3 ∧ (2 * m + 1).Prime := fun m hm ↦ by
        rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
        rcases Finset.mem_filter.mp hq with ⟨hqSq, htri⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hqSq).1 with ⟨_, hqP, hq8, _⟩
        exact Finset.mem_filter.mpr ⟨htri, by omega, by rwa [show 2 * ((q - 1) / 2) + 1 = q by omega]⟩
      exact_mod_cast (Finset.card_image_of_injOn hinj).symm.le.trans (Finset.card_le_card hsub)
    linarith
  have hgood_le : (Good.card : ℝ) ≤
      (((Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
        q.Prime ∧ q % 8 = 7 ∧ Squarefree ((q - 1) / 2) ∧
        ((q - 1) / 2).primeFactors.card ≤ 2 ∧
        (∀ r : ℕ, r.Prime → r ∣ (q - 1) / 2 → z₀ < r)).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hGood_sub)
  -- Rational margin: `8 * (487/500) - (1801/500)*(1792/1000) - (1801/500)*(3684/10000) - 3/1000 > 1/200`:
  have hmargin : (1 / 200 : ℝ) ≤
      (8 * (1 - d4_bar) - 1 / 1000) -
      (1 / 2) * (2 * A_bar * Real.log 6 + 1 / 1000) -
      (1 / 2) * (2 * A_bar * (3684 / 10000) + 1 / 1000) - 1 / 1000 := by
    have hlog6 := log_six_le
    unfold A_bar d4_bar
    linarith
  have hcomb : (1 / 200 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 ≤
      (8 * (1 - d4_bar) - 1 / 1000) * (cOdd / 4) * X / (Real.log X) ^ 2 -
      (1 / 2) * ((2 * A_bar * Real.log 6 + 1 / 1000) * (cOdd / 4) * X / (Real.log X) ^ 2) -
      (1 / 2) * ((2 * A_bar * (3684 / 10000) + 1 / 1000) * (cOdd / 4) * X / (Real.log X) ^ 2) -
      (1 / 1000 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hmargin (show 0 ≤ (cOdd / 4) * X / (Real.log X) ^ 2 by positivity)
    linarith [show (1 / 200 : ℝ) * ((cOdd / 4) * X / (Real.log X) ^ 2) =
      (1 / 200 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 by ring,
      show ((8 * (1 - d4_bar) - 1 / 1000) -
        (1 / 2) * (2 * A_bar * Real.log 6 + 1 / 1000) -
        (1 / 2) * (2 * A_bar * (3684 / 10000) + 1 / 1000) - 1 / 1000) *
        ((cOdd / 4) * X / (Real.log X) ^ 2) =
        (8 * (1 - d4_bar) - 1 / 1000) * (cOdd / 4) * X / (Real.log X) ^ 2 -
        (1 / 2) * ((2 * A_bar * Real.log 6 + 1 / 1000) * (cOdd / 4) * X / (Real.log X) ^ 2) -
        (1 / 2) * ((2 * A_bar * (3684 / 10000) + 1 / 1000) * (cOdd / 4) * X / (Real.log X) ^ 2) -
        (1 / 1000 : ℝ) * (cOdd / 4) * X / (Real.log X) ^ 2 by ring]
  linarith

/-! ### 5. Algebraic Transfer & Headline Theorems -/

lemma cyclotomicEval_two_primeFactors_ge_two {m b q : ℕ}
    (hm : 1 < m) (hsq : Squarefree m) (hb : 2 ≤ b)
    (hrough : ∀ r : ℕ, r.Prime → r ∣ m → b ≤ r)
    (hq : q.Prime) (hord : factorOrder q = m) (hq_lt : q + 1 < 2 ^ b) :
    2 ≤ (Nat.cyclotomicEval m 2).primeFactors.card := by
  have hz : Nat.IsZsigmondyPrime 2 m q :=
    (Nat.isZsigmondyPrime_iff_orderOf_eq_of_pos (by decide : 1 ≤ (2 : ℕ)) (by omega) hq).mpr
      (by simpa only [Nat.cast_ofNat, factorOrder] using hord)
  have hqdvd : q ∣ Nat.cyclotomicEval m 2 := hz.dvd_cyclotomicEval
  have hpos : 0 < Nat.cyclotomicEval m 2 :=
    Nat.pos_of_dvd_of_pos
      (Nat.cyclotomicEval_dvd_pow_sub_one dvd_rfl (by decide : 1 ≤ (2 : ℕ)))
      (mersenne_pos.mpr (by omega))
  have hmod : (Nat.cyclotomicEval m 2 : ZMod (2 ^ b)) = -1 :=
    cyclotomic_rough_minus hm hsq hrough
  obtain ⟨r, hrP, hrd, hrne⟩ := small_prime_second hpos hb hq hqdvd hq_lt hmod
  have hsub : ({q, r} : Finset ℕ) ⊆ (Nat.cyclotomicEval m 2).primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Nat.mem_primeFactors.mpr ⟨hq, hqdvd, hpos.ne'⟩
    · rw [Finset.mem_singleton.mp hx']
      exact Nat.mem_primeFactors.mpr ⟨hrP, hrd, hpos.ne'⟩
  calc 2 = ({q, r} : Finset ℕ).card := (Finset.card_pair hrne.symm).symm
    _ ≤ (Nat.cyclotomicEval m 2).primeFactors.card := Finset.card_le_card hsub

lemma pow_two_floor_gt_add_two :
    ∀ᶠ X : ℝ in Filter.atTop, ⌊X⌋₊ + 2 < 2 ^ ⌊X ^ (1 / 8 : ℝ)⌋₊ := by
  have hlog : Tendsto (fun X : ℝ ↦ Real.log X / X ^ (1 / 8 : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).tendsto_div_nhds_zero
    exact h
  filter_upwards [eventually_ge_atTop (Real.exp 32),
    hlog.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 16))] with X hXexp hlt
  have hX_pos : 0 < X := (Real.exp_pos 32).trans_le hXexp
  have hlogX : 32 ≤ Real.log X := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 32) hXexp
  set z₀ := ⌊X ^ (1 / 8 : ℝ)⌋₊
  have hz₀_r : X ^ (1 / 8 : ℝ) / 2 ≤ (z₀ : ℝ) := by
    have h2 : (2 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]
      linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log X * (1 / 8))]
    linarith [Nat.lt_floor_add_one (X ^ (1 / 8 : ℝ))]
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have hexp_half : Real.exp (1 / 2) < 2 := by
      have hsq : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have h := Real.log_lt_log (Real.exp_pos _) hexp_half
    rwa [Real.log_exp] at h
  have h1 := (div_lt_iff₀ (Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ))).mp hlt
  have h2 : Real.log X + 2 < (z₀ : ℝ) * Real.log 2 := by
    have hmul : (X ^ (1 / 8 : ℝ) / 2) * (1 / 2) ≤ (z₀ : ℝ) * Real.log 2 :=
      mul_le_mul hz₀_r hlog2.le (by norm_num) (by positivity)
    linarith
  have he2 : (2 : ℝ) < Real.exp 2 := by
    linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 2)]
  have hX2 : (⌊X⌋₊ : ℝ) + 2 < Real.exp (Real.log X + 2) := by
    rw [Real.exp_add, Real.exp_log hX_pos]
    have hfl : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX_pos.le
    have hX_gt4 : 4 < X := by
      have : Real.exp 2 < X := (Real.exp_lt_exp.mpr (by norm_num : (2 : ℝ) < 32)).trans_le hXexp
      have h22 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
      rw [← Real.exp_nat_mul] at h22; norm_num at h22; linarith
    nlinarith
  have hreal : ((⌊X⌋₊ + 2 : ℕ) : ℝ) < ((2 ^ z₀ : ℕ) : ℝ) := by
    push_cast
    calc (⌊X⌋₊ : ℝ) + 2 < Real.exp (Real.log X + 2) := hX2
      _ < Real.exp ((z₀ : ℝ) * Real.log 2) := Real.exp_lt_exp.mpr h2
      _ = (2 : ℝ) ^ z₀ := by
          rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
  exact_mod_cast hreal

/-- **Headline Dichotomy (`chen_mersenne_semiprime_dichotomy`)**:
unconditionally, either infinitely many prime exponents `p` give composite Mersenne numbers
`M_p = 2^p - 1`, or there exists `c > 0` such that eventually for large `X`, at least
`c * X / (Real.log X) ^ 2` distinct odd squarefree semiprimes `m = p₁ p₂ ≤ X` with all prime
factors `> X ^ (1 / 8)` satisfy `2 ≤ (Nat.cyclotomicEval m 2).primeFactors.card`. -/
theorem chen_mersenne_semiprime_dichotomy :
    Set.Infinite {p : ℕ | p.Prime ∧ ¬ (mersenne p).Prime} ∨
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in Filter.atTop,
        c * X / (Real.log X) ^ 2 ≤
          (((Finset.Icc 1 ⌊X⌋₊).filter fun m : ℕ ↦
            Odd m ∧ Squarefree m ∧ m.primeFactors.card = 2 ∧
            (∀ r : ℕ, r.Prime → r ∣ m → X ^ (1 / 8 : ℝ) < (r : ℝ)) ∧
            2 ≤ (Nat.cyclotomicEval m 2).primeFactors.card).card : ℝ) := by
  by_cases hinf : Set.Infinite {p : ℕ | p.Prime ∧ ¬ (mersenne p).Prime}
  · exact Or.inl hinf
  · right
    have hfin : {p : ℕ | p.Prime ∧ ¬ (mersenne p).Prime}.Finite := Set.not_infinite.mp hinf
    obtain ⟨P₀, hP₀⟩ : ∃ P₀ : ℕ, ∀ p : ℕ, p.Prime → P₀ < p → (mersenne p).Prime := by
      refine ⟨hfin.toFinset.sup id, fun p hp hgt ↦ ?_⟩
      by_contra hcomp
      have hmem : p ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hp, hcomp⟩
      have hle : p ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
      omega
    obtain ⟨c, hc, hSupply⟩ := chen_primes_mod_eight_lower
    refine ⟨c, hc, ?_⟩
    filter_upwards [hSupply, pow_two_floor_gt_add_two,
      eventually_ge_atTop (((max P₀ 3 : ℕ) + 1 : ℝ) ^ (8 : ℝ))] with X hSupX hpow2 hXP₀
    have hX_pos : 0 < X := lt_of_lt_of_le (by positivity) hXP₀
    set z₀ : ℕ := ⌊X ^ (1 / 8 : ℝ)⌋₊
    have hz₀_ge : max P₀ 3 + 1 ≤ z₀ := Nat.le_floor <| by
      have h1 := Real.rpow_le_rpow (by positivity) hXP₀ (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [← Real.rpow_mul (by positivity), show (8 : ℝ) * (1 / 8) = 1 by norm_num, Real.rpow_one] at h1
      exact_mod_cast h1
    let Qset := (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
      q.Prime ∧ q % 8 = 7 ∧ Squarefree ((q - 1) / 2) ∧
      ((q - 1) / 2).primeFactors.card ≤ 2 ∧
      (∀ r : ℕ, r.Prime → r ∣ (q - 1) / 2 → z₀ < r)
    let Mset := (Finset.Icc 1 ⌊X⌋₊).filter fun m : ℕ ↦
      Odd m ∧ Squarefree m ∧ m.primeFactors.card = 2 ∧
      (∀ r : ℕ, r.Prime → r ∣ m → X ^ (1 / 8 : ℝ) < (r : ℝ)) ∧
      2 ≤ (Nat.cyclotomicEval m 2).primeFactors.card
    have hinj : Set.InjOn (fun q ↦ (q - 1) / 2) (Qset : Set ℕ) := fun a ha b hb hab ↦ by
      have ha8 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2.2.1
      have hb8 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2.2.1
      dsimp at hab; omega
    have hmaps : Qset.image (fun q ↦ (q - 1) / 2) ⊆ Mset := fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
      rcases Finset.mem_filter.mp hq with ⟨hqI, hqP, hq8, hsq, hcard2, hrough⟩
      have hq_le : q ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hqI).2
      have hm_odd : Odd ((q - 1) / 2) := Nat.odd_iff.mpr (by omega)
      have hord_dvd : factorOrder q ∣ (q - 1) / 2 := seven_order_dvd_half hqP hq8
      have hord_gt1 : 1 < factorOrder q := by
        have hpos : 0 < factorOrder q := Nat.pos_of_dvd_of_pos hord_dvd (by omega)
        by_contra hle
        have h1 : factorOrder q = 1 := by omega
        have hdvd := factorOrder_dvd.mp (h1 ▸ dvd_rfl : factorOrder q ∣ 1)
        have hq2 := hqP.two_le
        have : mersenne 1 = 1 := by decide
        rw [this] at hdvd; exact hqP.ne_one (Nat.eq_one_of_dvd_one hdvd)
      have hord_not_prime : ¬ (factorOrder q).Prime := by
        intro hordP
        have hr_gt : z₀ < factorOrder q := hrough (factorOrder q) hordP hord_dvd
        have hMp : (mersenne (factorOrder q)).Prime := hP₀ (factorOrder q) hordP (by omega)
        have hqdvd : q ∣ mersenne (factorOrder q) := factorOrder_dvd.mp dvd_rfl
        have hq_eq : q = mersenne (factorOrder q) := (Nat.prime_dvd_prime_iff_eq hqP hMp).mp hqdvd
        have hbig : 2 ^ z₀ < mersenne (factorOrder q) := by
          unfold mersenne
          have hpow : 2 ^ (z₀ + 1) ≤ 2 ^ factorOrder q := Nat.pow_le_pow_right (by decide) (by omega)
          have h2z : 2 ≤ 2 ^ z₀ := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 1 ≤ z₀); simpa using this
          rw [pow_succ] at hpow; omega
        omega
      have hord_sq : Squarefree (factorOrder q) := hsq.squarefree_of_dvd hord_dvd
      have hord_pf_ge2 : 2 ≤ (factorOrder q).primeFactors.card := by
        by_contra hlt; push Not at hlt
        have hne0 : (factorOrder q).primeFactors.card ≠ 0 := by
          intro h0
          have hempty := Finset.card_eq_zero.mp h0
          obtain ⟨r, hrP, hrd⟩ := Nat.exists_prime_and_dvd (by omega : factorOrder q ≠ 1)
          have := Nat.mem_primeFactors.mpr ⟨hrP, hrd, by omega⟩
          rw [hempty] at this; exact Finset.notMem_empty _ this
        have h1 : (factorOrder q).primeFactors.card = 1 := by omega
        obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp h1
        have hprod := Nat.prod_primeFactors_of_squarefree hord_sq
        rw [hr_eq, Finset.prod_singleton] at hprod
        have hrP := Nat.prime_of_mem_primeFactors (hr_eq ▸ Finset.mem_singleton_self r)
        exact hord_not_prime (hprod ▸ hrP)
      have hpf_sub : (factorOrder q).primeFactors ⊆ ((q - 1) / 2).primeFactors :=
        Nat.primeFactors_mono hord_dvd (by omega)
      have hcard_eq2 : ((q - 1) / 2).primeFactors.card = 2 :=
        le_antisymm hcard2 (hord_pf_ge2.trans (Finset.card_le_card hpf_sub))
      have hpf_eq : (factorOrder q).primeFactors = ((q - 1) / 2).primeFactors :=
        Finset.eq_of_subset_of_card_le hpf_sub (by omega)
      have hord_eq : factorOrder q = (q - 1) / 2 := by
        rw [← Nat.prod_primeFactors_of_squarefree hord_sq, hpf_eq,
          Nat.prod_primeFactors_of_squarefree hsq]
      have hrough_r : ∀ r : ℕ, r.Prime → r ∣ (q - 1) / 2 → X ^ (1 / 8 : ℝ) < (r : ℝ) :=
        fun r hr hrd ↦ (Nat.floor_lt (by positivity)).mp (hrough r hr hrd)
      have hpf_cyc : 2 ≤ (Nat.cyclotomicEval ((q - 1) / 2) 2).primeFactors.card :=
        cyclotomicEval_two_primeFactors_ge_two (by omega) hsq (by omega)
          (fun r hr hrd ↦ (hrough r hr hrd).le) hqP hord_eq (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        hm_odd, hsq, hcard_eq2, hrough_r, hpf_cyc⟩
    have hcard_le : (Qset.card : ℝ) ≤ (Mset.card : ℝ) := by
      exact_mod_cast (Finset.card_image_of_injOn hinj).symm.le.trans (Finset.card_le_card hmaps)
    exact hSupX.trans hcard_le

lemma primitiveValue_eq_cyclotomicEval_of_not_intrinsic {n : ℕ}
    (h : ¬ ∃ p : ℕ, intrinsicIndex n p) :
    primitiveValue n = Nat.cyclotomicEval n 2 := by
  rw [primitiveValue, intrinsicFactor, dite_eq_right h, Nat.div_one]

lemma order_eq_of_primitiveValue_eq {m₁ m₂ q₁ q₂ : ℕ}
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

/-- **Geometric-Mean Fiber Bound**: if `F ⊆ [1, ⌊X⌋₊]` is a set of primes `q` with
`m ∣ q - 1` and `q ∣ 2^m - 1`, where `m > z₀ ≥ X^(1/8)/2` and `log X ≥ 64`, then
`F.card ≤ 3 * X^(1/2) / (log X)^(1/2)`.
Combines the progression bound `F.card ≤ X / m` with the divisor-product bound
`z₀ ^ F.card ≤ ∏ q ∈ F, q ≤ 2^m - 1 < 2^m`, giving `F.card ≤ 7 * m / log X`. -/
lemma factorOrder_fiber_le_three_sqrt {X : ℝ} {z₀ m : ℕ} {F : Finset ℕ}
    (hlogX : 64 ≤ Real.log X) (hX_pos : 0 < X)
    (hz₀_ge3 : 3 ≤ z₀) (hz₀_r : X ^ (1 / 8 : ℝ) / 2 ≤ (z₀ : ℝ))
    (hm_gt : z₀ < m)
    (hF : ∀ q ∈ F, q ∈ Finset.Icc 1 ⌊X⌋₊ ∧ q.Prime ∧ m ∣ q - 1 ∧ q ∣ mersenne m) :
    (F.card : ℝ) ≤ 3 * X ^ (1 / 2 : ℝ) / (Real.log X) ^ (1 / 2 : ℝ) := by
  have hlogX_pos : 0 < Real.log X := by linarith
  have hm_pos : 0 < m := by omega
  have hm_Rpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  -- Bound 1: `F.card ≤ X / m` from `m ∣ q - 1` for `q ∈ F ⊆ [1, ⌊X⌋₊]`.
  have hB1 : (F.card : ℝ) ≤ X / (m : ℝ) := by
    have hsub : F ⊆ (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ 2 ≤ q ∧ m ∣ q - 1 := fun q hq ↦ by
      obtain ⟨hqI, hqP, hmd, _⟩ := hF q hq
      exact Finset.mem_filter.mpr ⟨hqI, hqP.two_le, hmd⟩
    calc (F.card : ℝ)
        ≤ (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ 2 ≤ q ∧ m ∣ q - 1).card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ ((⌊X⌋₊ / m : ℕ) : ℝ) := Nat.cast_le.mpr (card_dvd_sub_one_le hm_pos ⌊X⌋₊)
      _ ≤ (⌊X⌋₊ : ℝ) / (m : ℝ) := Nat.cast_div_le
      _ ≤ X / (m : ℝ) := div_le_div_of_nonneg_right (Nat.floor_le hX_pos.le) hm_Rpos.le
  -- Bound 2: `F.card ≤ 7 * m / log X` from `z₀ ^ F.card ≤ ∏ q ∈ F, q ≤ 2^m - 1 < 2^m`.
  have hprod_dvd : (∏ q ∈ F, q) ∣ mersenne m :=
    Finset.prod_primes_dvd (mersenne m)
      (fun q hq ↦ (hF q hq).2.1.prime)
      (fun q hq ↦ (hF q hq).2.2.2)
  have hpow_lt : z₀ ^ F.card < 2 ^ m := by
    have hz_le_prod : z₀ ^ F.card ≤ ∏ q ∈ F, q := by
      calc z₀ ^ F.card = ∏ _q ∈ F, z₀ := by simp
        _ ≤ ∏ q ∈ F, q := Finset.prod_le_prod fun q hq ↦ by
            obtain ⟨_, hqP, hmd, _⟩ := hF q hq
            have hm_le : m ≤ q - 1 := Nat.le_of_dvd (by have := hqP.two_le; omega) hmd
            omega
    have hprod_le : ∏ q ∈ F, q ≤ mersenne m := Nat.le_of_dvd (mersenne_pos.mpr hm_pos) hprod_dvd
    have hmer_lt : mersenne m < 2 ^ m := by
      unfold mersenne; exact Nat.sub_lt (Nat.pow_pos (by decide : 0 < 2)) (by decide)
    omega
  have hlogz₀_ge : (1 / 10 : ℝ) * Real.log X ≤ Real.log (z₀ : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hz₀_r
    rw [Real.log_div (by positivity) two_ne_zero, Real.log_rpow hX_pos] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hB2 : (F.card : ℝ) ≤ 7 * (m : ℝ) / Real.log X := by
    have hcast : ((z₀ : ℝ) ^ F.card) < (2 : ℝ) ^ m := by exact_mod_cast hpow_lt
    have hlog_lt := Real.log_lt_log (by positivity) hcast
    rw [Real.log_pow, Real.log_pow] at hlog_lt
    have h10log2 : 10 * Real.log 2 ≤ 7 := by linarith [Real.log_two_lt_d9]
    have hmul : (F.card : ℝ) * ((1 / 10 : ℝ) * Real.log X) ≤ (m : ℝ) * Real.log 2 :=
      (mul_le_mul_of_nonneg_left hlogz₀_ge (Nat.cast_nonneg _)).trans hlog_lt.le
    rw [le_div_iff₀ hlogX_pos]
    nlinarith only [hmul, h10log2, hm_Rpos]
  -- Combine Bound 1 and Bound 2 via geometric mean:
  have hsq : (F.card : ℝ) ^ 2 ≤ (3 * X ^ (1 / 2 : ℝ) / (Real.log X) ^ (1 / 2 : ℝ)) ^ 2 := by
    have hprod_eq : (X / (m : ℝ)) * (7 * (m : ℝ) / Real.log X) = 7 * (X / Real.log X) := by
      field_simp [hm_Rpos.ne', hlogX_pos.ne']
    have hrhs_eq : (3 * X ^ (1 / 2 : ℝ) / (Real.log X) ^ (1 / 2 : ℝ)) ^ 2 =
        9 * (X / Real.log X) := by
      rw [div_pow, mul_pow, ← Real.rpow_natCast (X ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul hX_pos.le, ← Real.rpow_natCast ((Real.log X) ^ (1 / 2 : ℝ)) 2,
        ← Real.rpow_mul hlogX_pos.le]
      norm_num; ring
    have h1 : (F.card : ℝ) ^ 2 ≤ (X / (m : ℝ)) * (7 * (m : ℝ) / Real.log X) := by
      rw [sq]; exact mul_le_mul hB1 hB2 (Nat.cast_nonneg _) (by positivity)
    rw [hprod_eq] at h1
    rw [hrhs_eq]
    have hXL_pos : 0 ≤ X / Real.log X := by positivity
    linarith
  have hrhs_nn : 0 ≤ 3 * X ^ (1 / 2 : ℝ) / (Real.log X) ^ (1 / 2 : ℝ) := by positivity
  nlinarith only [hsq, hrhs_nn, show (0 : ℝ) ≤ (F.card : ℝ) from Nat.cast_nonneg _]

/-- **Unconditional Normalized Cyclotomic `P₂` Supply (`chen_cyclotomic_p2_unconditional`)**:
unconditionally, there exists `c > 0` such that eventually for large `X`, at least
`c * X ^ (1 / 2) / (Real.log X) ^ (3 / 2)` distinct normalized cyclotomic values
`primitiveValue m` with `m < X` odd, squarefree, `ω(m) ≤ 2`, and all prime factors
`> ⌊X ^ (1 / 8)⌋₊` satisfy `2 ≤ (primitiveValue m).primeFactors.card`. -/
theorem chen_cyclotomic_p2_unconditional :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in Filter.atTop,
      c * X ^ (1 / 2 : ℝ) / (Real.log X) ^ (3 / 2 : ℝ) ≤
        (((((Finset.range ⌈X⌉₊).filter fun m : ℕ ↦
          0 < m ∧ Odd m ∧ Squarefree m ∧ m.primeFactors.card ≤ 2 ∧
            (∀ r : ℕ, r.Prime → r ∣ m → ⌊X ^ (1 / 8 : ℝ)⌋₊ < r)).image
          primitiveValue).filter fun v : ℕ ↦ 2 ≤ v.primeFactors.card).card : ℝ) := by
  obtain ⟨c, hc, hSupply⟩ := chen_primes_mod_eight_lower
  refine ⟨c / 6, by positivity, ?_⟩
  have hlog2_pow : Tendsto (fun X : ℝ ↦ (Real.log X) ^ 2 / X ^ (1 / 8 : ℝ)) atTop (𝓝 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1 / 8)).tendsto_div_nhds_zero
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with X _
    simp
  filter_upwards [hSupply, pow_two_floor_gt_add_two, eventually_ge_atTop (Real.exp 64),
    hlog2_pow.eventually (eventually_lt_nhds (by positivity : 0 < c / 4))] with
      X hSupX hpow2 hXexp hdec
  have hX_pos : 0 < X := (Real.exp_pos 64).trans_le hXexp
  have hlogX : 64 ≤ Real.log X := by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 64) hXexp
  set z₀ : ℕ := ⌊X ^ (1 / 8 : ℝ)⌋₊
  have hz₀_ge3 : 3 ≤ z₀ := Nat.le_floor <| by
    have h1 : Real.exp 8 ≤ X ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]; exact Real.exp_le_exp.mpr (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 8 := by
      have h22 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
      rw [← Real.exp_nat_mul] at h22; norm_num at h22
      linarith [Real.exp_le_exp.mpr (by norm_num : (2 : ℝ) ≤ 8)]
    push_cast; exact h3.trans h1
  have hz₀_r : X ^ (1 / 8 : ℝ) / 2 ≤ (z₀ : ℝ) := by
    have h2 : (2 : ℝ) ≤ X ^ (1 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hX_pos]
      linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by linarith : (1 : ℝ) ≤ Real.log X * (1 / 8))]
    linarith [Nat.lt_floor_add_one (X ^ (1 / 8 : ℝ))]
  let Qset := (Finset.Icc 1 ⌊X⌋₊).filter fun q ↦
    q.Prime ∧ q % 8 = 7 ∧ Squarefree ((q - 1) / 2) ∧
    ((q - 1) / 2).primeFactors.card ≤ 2 ∧
    (∀ r : ℕ, r.Prime → r ∣ (q - 1) / 2 → z₀ < r)
  let Qint := Qset.filter fun q ↦ ∃ p : ℕ, intrinsicIndex (factorOrder q) p
  let Qgood := Qset.filter fun q ↦ ¬ ∃ p : ℕ, intrinsicIndex (factorOrder q) p
  have hQ_part : (Qset.card : ℝ) = (Qint.card : ℝ) + (Qgood.card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not (s := Qset)
      (p := fun q ↦ ∃ p : ℕ, intrinsicIndex (factorOrder q) p)
    exact_mod_cast h.symm
  -- At most `⌊X⌋₊ / z₀ ≤ 2 * X^(7/8) ≤ (c/2) * X / (log X)^2` primes in `Qset` have intrinsic `factorOrder q`:
  have hQint_le : (Qint.card : ℝ) ≤ (c / 2) * X / (Real.log X) ^ 2 := by
    have h_eq_m : ∀ q ∈ Qint,
        let p := intrinsicFactor (factorOrder q)
        p.Prime ∧ p ≤ ⌊X⌋₊ / z₀ ∧ q = 2 * (p * factorOrder p) + 1 := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqQ, ⟨p, hp_int⟩⟩
      rcases Finset.mem_filter.mp hqQ with ⟨hqI, hqP, hq8, hsq, hcard2, hrough⟩
      have hp_eq : intrinsicFactor (factorOrder q) = p := intrinsicFactor_eq hp_int
      dsimp only; rw [hp_eq]
      have hd_dvd : factorOrder q ∣ (q - 1) / 2 := seven_order_dvd_half hqP hq8
      have hd_sq : Squarefree (factorOrder q) := hsq.squarefree_of_dvd hd_dvd
      rcases hp_int with ⟨hpP, hpO, j, hj_pos, hd_eq⟩
      have hj1 : j = 1 := by
        by_contra hne
        have h2 : p * p ∣ factorOrder q :=
          (show p * p ∣ p ^ j by rw [← sq]; exact pow_dvd_pow p (by omega)).trans
            (hd_eq ▸ dvd_mul_right _ _)
        exact hpP.not_isUnit (hd_sq p h2)
      subst hj1; rw [pow_one] at hd_eq
      have hordp_gt1 : 1 < factorOrder p := by
        have hpos : 0 < factorOrder p := Nat.pos_of_dvd_of_pos (factorOrder_dvd_predecessor hpP hpO)
          (by have := hpP.two_le; omega)
        by_contra hle; have h1 : factorOrder p = 1 := by omega
        have hdvd := factorOrder_dvd.mp (h1 ▸ dvd_rfl : factorOrder p ∣ 1)
        have : mersenne 1 = 1 := by decide
        rw [this] at hdvd; exact hpP.ne_one (Nat.eq_one_of_dvd_one hdvd)
      obtain ⟨r, hrP, hrd⟩ := Nat.exists_prime_and_dvd (by omega : factorOrder p ≠ 1)
      have hr_dvd_m : r ∣ (q - 1) / 2 := (hrd.trans (dvd_mul_left _ p)).trans (hd_eq ▸ hd_dvd)
      have hr_gt : z₀ < r := hrough r hrP hr_dvd_m
      have hr_lt_p : r < p := by
        have h1 : r ≤ p - 1 := Nat.le_of_dvd (by have := hpP.two_le; omega)
          (hrd.trans (factorOrder_dvd_predecessor hpP hpO))
        omega
      have hpf_ge2 : 2 ≤ (factorOrder q).primeFactors.card := by
        have hsub : ({p, r} : Finset ℕ) ⊆ (factorOrder q).primeFactors := by
          have hd_ne0 : factorOrder q ≠ 0 := by
            rw [hd_eq]; exact (Nat.mul_pos hpP.pos (by omega)).ne'
          intro x hx; rcases Finset.mem_insert.mp hx with hxp | hx'
          · rw [hxp]
            exact Nat.mem_primeFactors.mpr ⟨hpP, hd_eq ▸ dvd_mul_right p _, hd_ne0⟩
          · rw [Finset.mem_singleton.mp hx']
            exact Nat.mem_primeFactors.mpr ⟨hrP, hd_eq ▸ hrd.trans (dvd_mul_left _ p), hd_ne0⟩
        calc 2 = ({p, r} : Finset ℕ).card := (Finset.card_pair hr_lt_p.ne').symm
          _ ≤ (factorOrder q).primeFactors.card := Finset.card_le_card hsub
      have hpf_eq : (factorOrder q).primeFactors = ((q - 1) / 2).primeFactors :=
        Finset.eq_of_subset_of_card_le (Nat.primeFactors_mono hd_dvd (by omega)) (by omega)
      have hd_eq_m : factorOrder q = (q - 1) / 2 := by
        rw [← Nat.prod_primeFactors_of_squarefree hd_sq, hpf_eq,
          Nat.prod_primeFactors_of_squarefree hsq]
      have hq_le : q ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hqI).2
      have hordp_ge_z0 : z₀ < factorOrder p := lt_of_lt_of_le hr_gt (Nat.le_of_dvd (by omega) hrd)
      have hp_le : p ≤ ⌊X⌋₊ / z₀ := (Nat.le_div_iff_mul_le (by omega)).mpr (by
        have h1 : p * z₀ ≤ p * factorOrder p := Nat.mul_le_mul_left p hordp_ge_z0.le
        rw [← hd_eq, hd_eq_m] at h1; omega)
      exact ⟨hpP, hp_le, by rw [← hd_eq, hd_eq_m]; omega⟩
    have hinj : Set.InjOn (fun q ↦ intrinsicFactor (factorOrder q)) (Qint : Set ℕ) := by
      intro q₁ hq₁ q₂ hq₂ heq
      have h1 := (h_eq_m q₁ (Finset.mem_coe.mp hq₁)).2.2
      have h2 := (h_eq_m q₂ (Finset.mem_coe.mp hq₂)).2.2
      dsimp only at heq
      rw [h1, h2, heq]
    have hsub : Qint.image (fun q ↦ intrinsicFactor (factorOrder q)) ⊆ Finset.Icc 1 (⌊X⌋₊ / z₀) := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      have ⟨hpP, hp_le, _⟩ := h_eq_m q hq
      exact Finset.mem_Icc.mpr ⟨hpP.one_le, hp_le⟩
    have hcard_nat : Qint.card ≤ ⌊X⌋₊ / z₀ := by
      calc Qint.card = (Qint.image (fun q ↦ intrinsicFactor (factorOrder q))).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (⌊X⌋₊ / z₀)).card := Finset.card_le_card hsub
        _ = ⌊X⌋₊ / z₀ := by simp
    have hcard_r : (Qint.card : ℝ) ≤ X / (z₀ : ℝ) :=
      (Nat.cast_le.mpr hcard_nat).trans
        (Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hX_pos.le) (by positivity)))
    have hstep2 : X / (z₀ : ℝ) ≤ 2 * X / X ^ (1 / 8 : ℝ) := by
      have h1 := div_le_div_of_nonneg_left hX_pos.le (by positivity) hz₀_r
      linarith [show X / (X ^ (1 / 8 : ℝ) / 2) = 2 * X / X ^ (1 / 8 : ℝ) by ring]
    have hstep3 : 2 * X / X ^ (1 / 8 : ℝ) ≤ (c / 2) * X / (Real.log X) ^ 2 := by
      have h1 := (div_lt_iff₀ (Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ))).mp hdec
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ)) (by positivity)]
      have h2 := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ 2 * X by positivity)
      linarith [show 2 * X * ((c / 4) * X ^ (1 / 8 : ℝ)) = (c / 2) * X * X ^ (1 / 8 : ℝ) by ring]
    exact hcard_r.trans (hstep2.trans hstep3)
  have hQgood_lb : (c / 2) * X / (Real.log X) ^ 2 ≤ (Qgood.card : ℝ) := by
    dsimp only [Qset] at hQ_part; dsimp only at hSupX
    linarith [show (c / 2) * X / (Real.log X) ^ 2 + (c / 2) * X / (Real.log X) ^ 2 =
      c * X / (Real.log X) ^ 2 by ring]
  -- Fiber lower bound on `Mgood := Qgood.image factorOrder`:
  let Mgood := Qgood.image factorOrder
  have hQgood_prop : ∀ q ∈ Qgood,
      q ∈ Finset.Icc 1 ⌊X⌋₊ ∧ q.Prime ∧ Odd q ∧ X ^ (1 / 8 : ℝ) < (factorOrder q : ℝ) := fun q hq ↦ by
    rcases Finset.mem_filter.mp hq with ⟨hqQ, _⟩
    rcases Finset.mem_filter.mp hqQ with ⟨hqI, hqP, hq8, _, _, hrough⟩
    have hd_dvd : factorOrder q ∣ (q - 1) / 2 := seven_order_dvd_half hqP hq8
    have hd_gt1 : 1 < factorOrder q := by
      have hpos : 0 < factorOrder q := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      by_contra hle; have h1 : factorOrder q = 1 := by omega
      have hdvd := factorOrder_dvd.mp (h1 ▸ dvd_rfl : factorOrder q ∣ 1)
      have : mersenne 1 = 1 := by decide
      rw [this] at hdvd; exact hqP.ne_one (Nat.eq_one_of_dvd_one hdvd)
    obtain ⟨r, hrP, hrd⟩ := Nat.exists_prime_and_dvd (by omega : factorOrder q ≠ 1)
    have hr_gt : z₀ < r := hrough r hrP (hrd.trans hd_dvd)
    have hd_gt : z₀ < factorOrder q := lt_of_lt_of_le hr_gt (Nat.le_of_dvd (by omega) hrd)
    exact ⟨hqI, hqP, Nat.odd_iff.mpr (by omega), (Nat.floor_lt (by positivity)).mp hd_gt⟩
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
      have ⟨_, _, _, hlt⟩ := hQgood_prop q₀ hq₀
      have hm_gt : z₀ < factorOrder q₀ := (Nat.floor_lt (by positivity)).mpr hlt
      refine factorOrder_fiber_le_three_sqrt hlogX hX_pos hz₀_ge3 hz₀_r hm_gt fun q hq ↦ ?_
      rcases Finset.mem_filter.mp hq with ⟨hqG, hfeq⟩
      have ⟨hqI, hqP, hqO, _⟩ := hQgood_prop q hqG
      exact ⟨hqI, hqP, hfeq ▸ factorOrder_dvd_predecessor hqP hqO,
        hfeq ▸ factorOrder_dvd.mp dvd_rfl⟩
    have hsum : (Qgood.card : ℝ) ≤
        (Mgood.card : ℝ) * (3 * X ^ (1 / 2 : ℝ) / (Real.log X) ^ (1 / 2 : ℝ)) := by
      rw [hpart]; exact (Finset.sum_le_sum hfib).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hden_pos : 0 < 3 * X ^ (1 / 2 : ℝ) / (Real.log X) ^ (1 / 2 : ℝ) := by
      have : 0 < Real.log X := by linarith
      positivity
    exact (div_le_iff₀ hden_pos).mpr hsum
  -- Injectivity of `primitiveValue` on `Mgood` and containment in the target set:
  have hinj_pv : Set.InjOn primitiveValue (Mgood : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hm₁) with ⟨q₁, hq₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hm₂) with ⟨q₂, hq₂, rfl⟩
    have ⟨_, hq₁P, _, hlt₁⟩ := hQgood_prop q₁ hq₁
    have ⟨_, hq₂P, _, hlt₂⟩ := hQgood_prop q₂ hq₂
    have hi₁ := (Finset.mem_filter.mp hq₁).2
    have hi₂ := (Finset.mem_filter.mp hq₂).2
    have hm₁_pos : 0 < factorOrder q₁ := by
      have : (0 : ℝ) < (factorOrder q₁ : ℝ) := lt_trans (by positivity) hlt₁
      exact_mod_cast this
    have hm₂_pos : 0 < factorOrder q₂ := by
      have : (0 : ℝ) < (factorOrder q₂ : ℝ) := lt_trans (by positivity) hlt₂
      exact_mod_cast this
    exact order_eq_of_primitiveValue_eq hm₁_pos hm₂_pos hq₁P hq₂P rfl rfl hi₁ hi₂ heq
  have hmaps_pv : Mgood.image primitiveValue ⊆
      (((Finset.range ⌈X⌉₊).filter fun m : ℕ ↦
        0 < m ∧ Odd m ∧ Squarefree m ∧ m.primeFactors.card ≤ 2 ∧
          (∀ r : ℕ, r.Prime → r ∣ m → z₀ < r)).image primitiveValue).filter
        fun v : ℕ ↦ 2 ≤ v.primeFactors.card := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨m, hm, rfl⟩
    rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
    rcases Finset.mem_filter.mp hq with ⟨hqQ, hnot_int⟩
    rcases Finset.mem_filter.mp hqQ with ⟨hqI, hqP, hq8, hsq, hcard2, hrough⟩
    have hq_le : q ≤ ⌊X⌋₊ := (Finset.mem_Icc.mp hqI).2
    have hd_dvd : factorOrder q ∣ (q - 1) / 2 := seven_order_dvd_half hqP hq8
    have hd_sq : Squarefree (factorOrder q) := hsq.squarefree_of_dvd hd_dvd
    have hd_pos : 0 < factorOrder q := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
    have hd_le_m : factorOrder q ≤ (q - 1) / 2 := Nat.le_of_dvd (by omega) hd_dvd
    have hd_lt_ceil : factorOrder q < ⌈X⌉₊ := by
      have h1 : (factorOrder q : ℝ) < X := by
        have hle : (factorOrder q : ℝ) ≤ ((q - 1) / 2 : ℕ) := Nat.cast_le.mpr hd_le_m
        have hqR : (q : ℝ) ≤ X := (Nat.cast_le.mpr hq_le).trans (Nat.floor_le hX_pos.le)
        have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hqP.two_le
        have hhalf : (((q - 1) / 2 : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : (q - 1) / 2 < q)
        linarith
      exact Nat.lt_ceil.mpr h1
    have hd_odd : Odd (factorOrder q) := (Nat.odd_iff.mpr (by omega : ((q - 1) / 2) % 2 = 1)).of_dvd_nat hd_dvd
    have hd_card2 : (factorOrder q).primeFactors.card ≤ 2 :=
      (Finset.card_le_card (Nat.primeFactors_mono hd_dvd (by omega))).trans hcard2
    have hd_rough : ∀ r : ℕ, r.Prime → r ∣ factorOrder q → z₀ < r :=
      fun r hr hrd ↦ hrough r hr (hrd.trans hd_dvd)
    have hd_gt1 : 1 < factorOrder q := by
      have ⟨_, _, _, hlt⟩ := hQgood_prop q hq
      have : (1 : ℝ) < X ^ (1 / 8 : ℝ) := by
        rw [Real.rpow_def_of_pos hX_pos]; exact Real.one_lt_exp_iff.mpr (by linarith)
      exact_mod_cast (lt_trans this hlt)
    have hpf_pv : 2 ≤ (primitiveValue (factorOrder q)).primeFactors.card := by
      rw [primitiveValue_eq_cyclotomicEval_of_not_intrinsic hnot_int]
      exact cyclotomicEval_two_primeFactors_ge_two hd_gt1 hd_sq (by omega)
        (fun r hr hrd ↦ (hd_rough r hr hrd).le) hqP rfl (by omega)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨factorOrder q, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hd_lt_ceil, hd_pos, hd_odd, hd_sq, hd_card2, hd_rough⟩, rfl⟩,
        hpf_pv⟩
  have hfinal_card : (Mgood.card : ℝ) ≤
      (((((Finset.range ⌈X⌉₊).filter fun m : ℕ ↦
        0 < m ∧ Odd m ∧ Squarefree m ∧ m.primeFactors.card ≤ 2 ∧
          (∀ r : ℕ, r.Prime → r ∣ m → z₀ < r)).image primitiveValue).filter
        fun v : ℕ ↦ 2 ≤ v.primeFactors.card).card : ℝ) := by
    exact_mod_cast (Finset.card_image_of_injOn hinj_pv).symm.le.trans (Finset.card_le_card hmaps_pv)
  have hlogX_pos : 0 < Real.log X := by linarith
  have hpow_eq : ((c / 2) * X / (Real.log X) ^ 2) /
        (3 * X ^ (1 / 2 : ℝ) / (Real.log X) ^ (1 / 2 : ℝ)) =
      (c / 6) * X ^ (1 / 2 : ℝ) / (Real.log X) ^ (3 / 2 : ℝ) := by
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
  calc (c / 6) * X ^ (1 / 2 : ℝ) / (Real.log X) ^ (3 / 2 : ℝ)
      = ((c / 2) * X / (Real.log X) ^ 2) /
          (3 * X ^ (1 / 2 : ℝ) / (Real.log X) ^ (1 / 2 : ℝ)) := hpow_eq.symm
    _ ≤ (Qgood.card : ℝ) / (3 * X ^ (1 / 2 : ℝ) / (Real.log X) ^ (1 / 2 : ℝ)) :=
        div_le_div_of_nonneg_right hQgood_lb (by positivity)
    _ ≤ (Mgood.card : ℝ) := hMgood_lb
    _ ≤ _ := hfinal_card

end MersennePrimes.ChenCyclotomicP2
