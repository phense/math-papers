module

public import checks.focused.GoldfeldSelbergBound
public import PaperLib.NumberTheory.Sieve.LogIntegralEquidistribution
public import PaperLib.NumberTheory.EulerProduct.MertensFirst
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Tactic

/-!
# Goldfeld Prime Supply with Large Rough Predecessor Factor

Proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
that for every even modulus `M ≥ 2`, coprime residue `u₀`, bounded `M`-adic valuation in `q - 1`,
and every exponent `1 / 2 < α < 1 - (1 / 2) * exp (-1 / 4) ≈ 0.6105996`, the set of primes `q ≤ X`
with `q ≡ u₀ (mod M)`, `(q - 1)` coprime to all primes `≤ ⌊(log X)^2⌋₊` not dividing `M`, and
`P^+(q - 1) > X ^ α` has cardinality at least `C * X / (log X * log (log X))`.

Uses only `PaperLib`'s Bombieri–Vinogradov (`Nat.elliottHalberstamAt_of_lt_half`), Rosser–Iwaniec
Fundamental Lemma (`BetaSieveLemma`), Mertens' first theorem (`MertensFirst`), and our two-regime
Selberg upper bound (`goldfeld_selberg_upper`), with a purely elementary telescoping Riemann upper
sum in place of `MeasureTheory`.
-/

public section
noncomputable section

namespace MersennePrimes.Goldfeld

open Finset Real Filter
open scoped Topology Classical

private lemma sum_union_le_real {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x ∈ s ∪ t, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h1 := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x hx ↦
    hf x (Finset.mem_union_left _ (Finset.mem_inter.mp hx).1)
  linarith

private lemma sum_biUnion_le_real {ι α : Type*} [DecidableEq α] {s : Finset ι} {t : ι → Finset α}
    {f : α → ℝ} (hf : ∀ x ∈ s.biUnion t, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a u hau ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hau]
    have h1 := sum_union_le_real (s := t a) (t := u.biUnion t) (f := f) (fun x hx ↦ by
      rw [← Finset.biUnion_insert] at hx; exact hf x hx)
    have h2 := ih (fun x hx ↦ hf x (Finset.mem_biUnion.mpr <| by
      rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
      exact ⟨i, Finset.mem_insert_of_mem hi, hxi⟩))
    linarith

/-- Primes `q ≤ X` with `q ≡ u₀ [MOD M]`, `(q - 1)` coprime to `siftProd M ⌊(log X)^2⌋₊`,
and possessing a prime divisor `P ∣ q - 1` exceeding `X ^ α`. -/
@[expose] def goldfeldPrimes (M u₀ : ℕ) (α X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
    q.Prime ∧ q % M = u₀ % M ∧
    (q - 1).Coprime (siftProd M ⌊(Real.log X) ^ 2⌋₊) ∧
    ∃ P : ℕ, P.Prime ∧ P ∣ q - 1 ∧ X ^ α < (P : ℝ)

/-! ### 1. CRT Bridge to `Nat.primeCountingMod` and `logIntegral` Helpers -/

private lemma card_primes_mod_dvd_eq_primeCountingMod {M u₀ k : ℕ} (hcop_uM : u₀.Coprime M)
    (hcop_kM : k.Coprime M) (X : ℝ) :
    ∃ a : ℤ, IsCoprime a ((M * k : ℕ) : ℤ) ∧
      ((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ q.Prime ∧ q % M = u₀ % M ∧ k ∣ q - 1).card =
        Nat.primeCountingMod X (M * k) a := by
  let cr := Nat.chineseRemainder hcop_kM.symm u₀ 1
  refine ⟨(cr.val : ℤ), ?_, ?_⟩
  · have hcM : cr.val.Coprime M := Nat.Coprime.symm (by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, show cr.val % M = u₀ % M from cr.property.1,
        ← Nat.gcd_rec]
      exact hcop_uM.symm.gcd_eq_one)
    have hck : cr.val.Coprime k := Nat.Coprime.symm (by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, show cr.val % k = 1 % k from cr.property.2,
        ← Nat.gcd_rec]
      exact (Nat.coprime_one_left k).symm.gcd_eq_one)
    exact Int.isCoprime_iff_gcd_eq_one.mpr (by
      rw [Int.gcd_natCast_natCast]; exact (hcM.mul_right hck).gcd_eq_one)
  · rw [Nat.primeCountingMod_def]
    congr 1; ext q
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hqI, hqP, hqM, hqk⟩
      refine ⟨hqI, hqP, ?_⟩
      have hq1 : q ≡ 1 [MOD k] := by
        obtain ⟨t, ht⟩ := hqk
        have hqeq : q = k * t + 1 := by have := hqP.one_le; omega
        change q % k = 1 % k
        rw [hqeq, Nat.mul_add_mod]
      have hmod : q ≡ cr.val [MOD M * k] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop_kM.symm).mp
          ⟨(show q ≡ u₀ [MOD M] from hqM).trans cr.property.1.symm, hq1.trans cr.property.2.symm⟩
      exact Int.natCast_modEq_iff.mpr hmod
    · rintro ⟨hqI, hqP, hmodZ⟩
      have hmod : q ≡ cr.val [MOD M * k] := Int.natCast_modEq_iff.mp hmodZ
      have hM : q ≡ u₀ [MOD M] := (hmod.of_dvd (dvd_mul_right M k)).trans cr.property.1
      have hk : q ≡ 1 [MOD k] := (hmod.of_dvd (dvd_mul_left k M)).trans cr.property.2
      refine ⟨hqI, hqP, hM, ?_⟩
      have hq1 : 1 ≤ q := hqP.one_le
      have hsub : (q - 1 : ℕ) ≡ 0 [MOD k] := by
        have h1 : (q - 1) + 1 ≡ 0 + 1 [MOD k] := by simpa [Nat.sub_add_cancel hq1] using hk
        exact Nat.ModEq.add_right_cancel' 1 h1
      exact Nat.dvd_of_mod_eq_zero hsub

private lemma abs_card_primes_mod_dvd_sub_logIntegral {M u₀ k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k)
    (hcop_uM : u₀.Coprime M) (hcop_kM : k.Coprime M) {X : ℝ} (hX : 2 ≤ X) :
    |(((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ q.Prime ∧ q % M = u₀ % M ∧ k ∣ q - 1).card : ℝ) -
      TauCeti.Real.logIntegral X / ((M.totient : ℝ) * (k.totient : ℝ))| ≤
      Nat.maxPrimeCountingLiModErrorInterval X (M * k) := by
  obtain ⟨a, ha_cop, hcard⟩ := card_primes_mod_dvd_eq_primeCountingMod hcop_uM hcop_kM X
  rw [hcard, ← Nat.cast_mul, ← Nat.totient_mul hcop_kM.symm]
  exact Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModErrorInterval
    hX le_rfl (Nat.mul_pos hM hk) ha_cop

private lemma logIntegral_asymptotic_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop,
      (1 - ε) * (X / Real.log X) ≤ TauCeti.Real.logIntegral X ∧
      TauCeti.Real.logIntegral X ≤ (1 + ε) * (X / Real.log X) := by
  have ht := TauCeti.Real.tendsto_logIntegral_mul_log_div_atTop
  filter_upwards [ht.eventually (eventually_gt_nhds (by linarith : 1 - ε < 1)),
    ht.eventually (eventually_lt_nhds (by linarith : 1 < 1 + ε)),
    eventually_gt_atTop (Real.exp 2)] with X hlo hhi hX
  have hX_pos : 0 < X := (Real.exp_pos 2).trans hX
  have hlog_pos : 0 < Real.log X := by
    have : (2 : ℝ) < Real.log X := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hX
    linarith
  have hdiv_pos : 0 < X / Real.log X := div_pos hX_pos hlog_pos
  have heq : TauCeti.Real.logIntegral X * Real.log X / X =
      TauCeti.Real.logIntegral X / (X / Real.log X) := by field_simp
  rw [heq] at hlo hhi
  exact ⟨(le_div_iff₀ hdiv_pos).mp hlo.le, (div_le_iff₀ hdiv_pos).mp hhi.le⟩

/-! ### 2. Mertens Interval Sum and Telescoping Riemann Upper Sum -/

private lemma mertens_first_interval_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : ℝ, 2 ≤ u → u ≤ v →
      (∑ p ∈ (Finset.Icc 1 ⌊v⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ u < (p : ℝ)),
          Real.log (p : ℝ) / ((p : ℝ) - 1)) ≤
        (1 + 1 / (u - 1)) * (Real.log (v / u) + C) := by
  obtain ⟨C₀, hC₀, hM⟩ := EulerProduct.exists_abs_sum_primesLE_log_div_sub_log_sub_mertensFirstConstant_le 0
  refine ⟨2 * C₀, by positivity, fun u v hu huv ↦ ?_⟩
  have hv2 : 2 ≤ v := hu.trans huv
  have hu_pos : 0 < u := by linarith
  have hv_pos : 0 < v := by linarith
  have hu1_pos : 0 < u - 1 := by linarith
  have hset : (Finset.Icc 1 ⌊v⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ u < (p : ℝ)) =
      Nat.primesLE ⌊v⌋₊ \ Nat.primesLE ⌊u⌋₊ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_, hpv⟩, hp, hup⟩
      refine ⟨⟨hpv, hp⟩, fun ⟨hpu, _⟩ ↦ ?_⟩
      have : (p : ℝ) ≤ u := (Nat.cast_le.mpr hpu).trans (Nat.floor_le hu_pos.le)
      linarith
    · rintro ⟨⟨hpv, hp⟩, hnot⟩
      refine ⟨⟨hp.one_le, hpv⟩, hp, ?_⟩
      by_contra! hle
      exact hnot ⟨Nat.le_floor hle, hp⟩
  have hsub : Nat.primesLE ⌊u⌋₊ ⊆ Nat.primesLE ⌊v⌋₊ := fun p hp ↦ by
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_mono huv), hp.2⟩
  have hdiff_sum : (∑ p ∈ Nat.primesLE ⌊v⌋₊ \ Nat.primesLE ⌊u⌋₊, Real.log (p : ℝ) / (p : ℝ)) ≤
      Real.log (v / u) + 2 * C₀ := by
    have hsplit : (∑ p ∈ Nat.primesLE ⌊v⌋₊ \ Nat.primesLE ⌊u⌋₊, Real.log (p : ℝ) / (p : ℝ)) =
        (∑ p ∈ Nat.primesLE ⌊v⌋₊, Real.log (p : ℝ) / (p : ℝ)) -
          (∑ p ∈ Nat.primesLE ⌊u⌋₊, Real.log (p : ℝ) / (p : ℝ)) := by
      have := Finset.sum_sdiff hsub (f := fun p : ℕ ↦ Real.log (p : ℝ) / (p : ℝ))
      linarith
    have hmv := hM v hv2
    have hmu := hM u hu
    rw [pow_zero, div_one] at hmv hmu
    rw [hsplit, Real.log_div hv_pos.ne' hu_pos.ne']
    linarith [(abs_le.mp hmv).2, (abs_le.mp hmu).1]
  have hterm : ∀ p ∈ (Finset.Icc 1 ⌊v⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ u < (p : ℝ)),
      Real.log (p : ℝ) / ((p : ℝ) - 1) ≤ (1 + 1 / (u - 1)) * (Real.log (p : ℝ) / (p : ℝ)) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hpP, hup⟩
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hfrac : (p : ℝ) / ((p : ℝ) - 1) ≤ 1 + 1 / (u - 1) := by
      have heq1 : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by field_simp; ring
      rw [heq1]
      gcongr
    have heq2 : Real.log (p : ℝ) / ((p : ℝ) - 1) =
        ((p : ℝ) / ((p : ℝ) - 1)) * (Real.log (p : ℝ) / (p : ℝ)) := by
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      field_simp
    rw [heq2]
    exact mul_le_mul_of_nonneg_right hfrac (div_nonneg hlog_nn (by linarith))
  calc (∑ p ∈ (Finset.Icc 1 ⌊v⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ u < (p : ℝ)),
          Real.log (p : ℝ) / ((p : ℝ) - 1))
      ≤ ∑ p ∈ (Finset.Icc 1 ⌊v⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ u < (p : ℝ)),
          (1 + 1 / (u - 1)) * (Real.log (p : ℝ) / (p : ℝ)) := Finset.sum_le_sum hterm
    _ = (1 + 1 / (u - 1)) *
          ∑ p ∈ Nat.primesLE ⌊v⌋₊ \ Nat.primesLE ⌊u⌋₊, Real.log (p : ℝ) / (p : ℝ) := by
        rw [← Finset.mul_sum, hset]
    _ ≤ (1 + 1 / (u - 1)) * (Real.log (v / u) + 2 * C₀) :=
        mul_le_mul_of_nonneg_left hdiff_sum (by positivity)

private lemma riemann_upper_sum_le {a b : ℝ} (hab : a < b) (hb1 : b < 1) {N : ℕ} (hN : 1 ≤ N) :
    let h := (b - a) / (N : ℝ)
    (∑ j ∈ Finset.range N, h / (1 - (a + ((j + 1 : ℕ) : ℝ) * h))) ≤
      (1 + h / (1 - b)) * Real.log ((1 - a) / (1 - b)) := by
  intro h
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hN_pos
  have h1b : 0 < 1 - b := sub_pos.mpr hb1
  have h1a : 0 < 1 - a := by linarith
  have hterm : ∀ j ∈ Finset.range N,
      h / (1 - (a + ((j + 1 : ℕ) : ℝ) * h)) ≤
        (1 + h / (1 - b)) *
          (Real.log (1 - (a + (j : ℝ) * h)) - Real.log (1 - (a + ((j + 1 : ℕ) : ℝ) * h))) := by
    intro j hj
    have hjN : j + 1 ≤ N := Finset.mem_range.mp hj
    have hθ1_le : a + ((j + 1 : ℕ) : ℝ) * h ≤ b := by
      have hjR : ((j + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hjN
      have hmul : ((j + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hjR hh_pos.le
      have hNh : (N : ℝ) * h = b - a := mul_div_cancel₀ (b - a) hN_pos.ne'
      linarith
    set d1 : ℝ := 1 - (a + ((j + 1 : ℕ) : ℝ) * h)
    set d0 : ℝ := 1 - (a + (j : ℝ) * h)
    have hd1_pos : 0 < d1 := by dsimp only [d1]; linarith
    have hd0_eq : d0 = d1 + h := by dsimp only [d0, d1]; push_cast; ring
    have hd0_pos : 0 < d0 := by linarith
    set t : ℝ := h / d1
    have ht_pos : 0 < t := div_pos hh_pos hd1_pos
    have h1t_eq : 1 + t = d0 / d1 := by dsimp only [t]; rw [hd0_eq]; field_simp
    have hlog_ge : t ≤ (1 + t) * Real.log (1 + t) := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1 + t))
      rw [Real.log_inv] at h1
      have h2 : t / (1 + t) ≤ Real.log (1 + t) := by
        have heq : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
        linarith
      exact (div_le_iff₀ (by linarith : 0 < 1 + t)).mp h2 |>.trans_eq (mul_comm _ _)
    have ht_le : t ≤ h / (1 - b) := div_le_div_of_nonneg_left hh_pos.le h1b (by dsimp only [d1]; linarith)
    have hlog_nn : 0 ≤ Real.log (1 + t) := Real.log_nonneg (by linarith)
    calc t ≤ (1 + t) * Real.log (1 + t) := hlog_ge
      _ ≤ (1 + h / (1 - b)) * Real.log (1 + t) :=
          mul_le_mul_of_nonneg_right (by linarith) hlog_nn
      _ = (1 + h / (1 - b)) * (Real.log d0 - Real.log d1) := by
          rw [h1t_eq, Real.log_div hd0_pos.ne' hd1_pos.ne']
  have htele : (∑ j ∈ Finset.range N,
      (Real.log (1 - (a + (j : ℝ) * h)) - Real.log (1 - (a + ((j + 1 : ℕ) : ℝ) * h)))) =
      Real.log ((1 - a) / (1 - b)) := by
    have hsum := Finset.sum_range_sub' (fun j : ℕ ↦ Real.log (1 - (a + (j : ℝ) * h))) N
    simp only [Nat.cast_zero, zero_mul, add_zero] at hsum
    have hNh : (N : ℝ) * h = b - a := mul_div_cancel₀ (b - a) hN_pos.ne'
    have hsub : 1 - (a + (N : ℝ) * h) = 1 - b := by linarith
    rw [hsum, hsub, Real.log_div h1a.ne' h1b.ne']
  calc (∑ j ∈ Finset.range N, h / (1 - (a + ((j + 1 : ℕ) : ℝ) * h)))
      ≤ ∑ j ∈ Finset.range N, (1 + h / (1 - b)) *
          (Real.log (1 - (a + (j : ℝ) * h)) - Real.log (1 - (a + ((j + 1 : ℕ) : ℝ) * h))) :=
        Finset.sum_le_sum hterm
    _ = (1 + h / (1 - b)) * Real.log ((1 - a) / (1 - b)) := by rw [← Finset.mul_sum, htele]

/-! ### 3. Step 1: Lower Bound on $\sum_{q \in Q(X)} \log (q - 1)$ via Beta-Sieve + BV -/

private lemma sifted_primes_count_lower {M u₀ : ℕ} (hM : 1 ≤ M) (h2M : 2 ∣ M)
    (hcop : u₀.Coprime M) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop,
      let b := ⌊(Real.log X) ^ 2⌋₊
      (1 - δ) * (siftDensity M b / (M.totient : ℝ)) * (X / Real.log X) ≤
        (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
            q.Prime ∧ q % M = u₀ % M ∧ (q - 1).Coprime (siftProd M b)).card : ℝ) := by
  obtain ⟨K, hK1, hdim⟩ := exists_isOneSidedSieveDimension_inv_totient
  obtain ⟨cV, hcV, hVlow⟩ := siftDensity_lower
  obtain ⟨C_BV, hC_BV, hBV⟩ := (Nat.elliottHalberstamAt_iff _).mp
    (Nat.elliottHalberstamAt_of_lt_half (ϑ := 1 / 3) (by norm_num)) 5 (by norm_num)
  have hK_pos : 0 < K := by linarith
  have hMt_pos : (0 : ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr hM
  set δ' : ℝ := min (δ / 4) (1 / 4)
  have hδ' : 0 < δ' := lt_min (by positivity) (by norm_num)
  have hδ'_le : δ' ≤ 1 / 4 := min_le_right _ _
  have h_s_big : ∀ᶠ X : ℝ in atTop,
      10 ≤ (1 / 4) * Real.log X / Real.log ((Real.log X) ^ 2 + 2) ∧
      Real.exp (9 - (1 / 4) * Real.log X / Real.log ((Real.log X) ^ 2 + 2)) * K ^ 10 ≤ δ' := by
    have hlim : Tendsto (fun X : ℝ ↦ Real.log ((Real.log X) ^ 2 + 2) / Real.log X) atTop (𝓝 0) := by
      have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
      have h2 : Tendsto (fun X : ℝ ↦ 3 * (Real.log (Real.log X) / (Real.log X) ^ (1 : ℝ))) atTop (𝓝 0) := by
        simpa using (h1.comp Real.tendsto_log_atTop).const_mul 3
      refine squeeze_zero' ?_ ?_ h2
      · filter_upwards [eventually_gt_atTop (Real.exp 2)] with X hX
        have hlog : 2 < Real.log X := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hX
        exact div_nonneg (Real.log_nonneg (by nlinarith)) (by linarith)
      · filter_upwards [eventually_gt_atTop (Real.exp 4)] with X hX
        have hlog : 4 < Real.log X := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 4) hX
        have hle : (Real.log X) ^ 2 + 2 ≤ (Real.log X) ^ 3 := by nlinarith
        have hlog_le : Real.log ((Real.log X) ^ 2 + 2) ≤ 3 * Real.log (Real.log X) := by
          have := Real.log_le_log (by nlinarith) hle
          rw [Real.log_pow] at this; push_cast at this; linarith
        rw [Real.rpow_one, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hlog_le (by linarith)
    set T : ℝ := max 10 (9 - Real.log (δ' / K ^ 10))
    have hT_pos : 0 < T := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    filter_upwards [hlim.eventually (eventually_lt_nhds (by positivity : 0 < 1 / (4 * T))),
      eventually_gt_atTop (Real.exp 4)] with X hX_lim hX
    have hlog4 : 4 < Real.log X := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 4) hX
    have hlogb_pos : 0 < Real.log ((Real.log X) ^ 2 + 2) := Real.log_pos (by nlinarith)
    have hdiv : T ≤ (1 / 4) * Real.log X / Real.log ((Real.log X) ^ 2 + 2) := by
      have h1 : Real.log ((Real.log X) ^ 2 + 2) < (1 / (4 * T)) * Real.log X :=
        (div_lt_iff₀ (by linarith)).mp hX_lim
      rw [le_div_iff₀ hlogb_pos]
      have h2 := mul_lt_mul_of_pos_left h1 hT_pos
      have hsimp : T * (1 / (4 * T) * Real.log X) = (1 / 4) * Real.log X := by field_simp
      linarith
    refine ⟨(le_max_left _ _).trans hdiv, ?_⟩
    have h9 : 9 - (1 / 4) * Real.log X / Real.log ((Real.log X) ^ 2 + 2) ≤ Real.log (δ' / K ^ 10) := by
      have := (le_max_right 10 _).trans hdiv; linarith
    have hexp := (Real.exp_le_exp.mpr h9).trans_eq (Real.exp_log (div_pos hδ' (pow_pos hK_pos 10)))
    exact (le_div_iff₀ (pow_pos hK_pos 10)).mp hexp
  have h_err_small : ∀ᶠ X : ℝ in atTop,
      C_BV * X / (Real.log X) ^ 5 ≤
        δ' * (cV / (Real.log ((Real.log X) ^ 2) * (M.totient : ℝ))) * (X / Real.log X) ∧
      (M : ℝ) * X ^ ((1 : ℝ) / 4) ≤ X ^ ((1 : ℝ) / 3) ∧
      Real.exp 10 ≤ X := by
    have hpow := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 12)).eventually (eventually_ge_atTop (M : ℝ))
    have hlog3 : ∀ᶠ X : ℝ in atTop,
        C_BV * (M.totient : ℝ) * (2 * Real.log X) ≤ δ' * cV * (Real.log X) ^ 4 := by
      filter_upwards [(Real.tendsto_log_atTop).eventually
        (eventually_ge_atTop (max 10 (C_BV * (M.totient : ℝ) * 2 / (δ' * cV) + 1)))] with X hX
      have h10 : 10 ≤ Real.log X := (le_max_left _ _).trans hX
      have hbig : C_BV * (M.totient : ℝ) * 2 / (δ' * cV) + 1 ≤ Real.log X := (le_max_right _ _).trans hX
      have h1 : C_BV * (M.totient : ℝ) * 2 ≤ δ' * cV * Real.log X := by
        have := (div_le_iff₀ (mul_pos hδ' hcV)).mp (by linarith : C_BV * (M.totient : ℝ) * 2 / (δ' * cV) ≤ Real.log X)
        linarith
      have hsq : 1 ≤ (Real.log X) ^ 2 := by nlinarith
      have h2 : (Real.log X) ^ 2 ≤ (Real.log X) ^ 4 := by
        calc (Real.log X) ^ 2 = (Real.log X) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (Real.log X) ^ 2 * (Real.log X) ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
          _ = (Real.log X) ^ 4 := by ring
      calc C_BV * (M.totient : ℝ) * (2 * Real.log X)
          = (C_BV * (M.totient : ℝ) * 2) * Real.log X := by ring
        _ ≤ (δ' * cV * Real.log X) * Real.log X := mul_le_mul_of_nonneg_right h1 (by linarith)
        _ = δ' * cV * (Real.log X) ^ 2 := by ring
        _ ≤ δ' * cV * (Real.log X) ^ 4 := mul_le_mul_of_nonneg_left h2 (by positivity)
    filter_upwards [hpow, hlog3, eventually_ge_atTop (Real.exp 10)] with X hMpow hlog3X hexp10
    have hX_pos : 0 < X := (Real.exp_pos 10).trans_le hexp10
    have hlog10 : 10 ≤ Real.log X := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 10) hexp10
    have hlogb_le : Real.log ((Real.log X) ^ 2) ≤ 2 * Real.log X := by
      rw [Real.log_pow]; push_cast
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log X)]
    have hlogb_pos : 0 < Real.log ((Real.log X) ^ 2) := Real.log_pos (by nlinarith)
    refine ⟨?_, ?_, hexp10⟩
    · have h1 : C_BV * (M.totient : ℝ) * Real.log ((Real.log X) ^ 2) ≤ δ' * cV * (Real.log X) ^ 4 :=
        (mul_le_mul_of_nonneg_left hlogb_le (by positivity)).trans hlog3X
      have hden_pos : 0 < Real.log ((Real.log X) ^ 2) * (M.totient : ℝ) * (Real.log X) ^ 5 := by positivity
      rw [show δ' * (cV / (Real.log ((Real.log X) ^ 2) * (M.totient : ℝ))) * (X / Real.log X) =
          (δ' * cV * X) / (Real.log ((Real.log X) ^ 2) * (M.totient : ℝ) * Real.log X) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have heq1 : C_BV * X * (Real.log ((Real.log X) ^ 2) * (M.totient : ℝ) * Real.log X) =
          (C_BV * (M.totient : ℝ) * Real.log ((Real.log X) ^ 2)) * (X * Real.log X) := by ring
      have heq2 : δ' * cV * X * (Real.log X) ^ 5 = (δ' * cV * (Real.log X) ^ 4) * (X * Real.log X) := by ring
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    · calc (M : ℝ) * X ^ ((1 : ℝ) / 4)
          ≤ X ^ ((1 : ℝ) / 12) * X ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right hMpow (Real.rpow_nonneg hX_pos.le _)
        _ = X ^ ((1 : ℝ) / 3) := by rw [← Real.rpow_add hX_pos]; norm_num
  filter_upwards [logIntegral_asymptotic_bounds hδ', h_s_big, h_err_small] with X hli hs herr
  rcases hli with ⟨hli_lo, _⟩
  rcases hs with ⟨hs10, hexp_le⟩
  rcases herr with ⟨herr_le, hM_pow, hexp10⟩
  intro b
  have hX_pos : 0 < X := (Real.exp_pos 10).trans_le hexp10
  have hX2 : 2 ≤ X := (Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 10))).trans hexp10
  have hlog10 : 10 ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 10) hexp10
  have hb3 : 3 ≤ b := Nat.le_floor (by push_cast; nlinarith)
  have hb_le : (b : ℝ) ≤ (Real.log X) ^ 2 := Nat.floor_le (by positivity)
  set W := siftProd M b
  set D : ℝ := X ^ ((1 : ℝ) / 4)
  set z : ℝ := (b : ℝ) + 1
  set s_val : ℝ := (1 / 4) * Real.log X / Real.log z
  have hW_sq : Squarefree W := siftProd_squarefree M b
  have hW_pos : 0 < W := siftProd_pos M b
  have hz2 : 2 ≤ z := by
    dsimp only [z]
    have : (3 : ℝ) ≤ b := by exact_mod_cast hb3
    linarith
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hlogz_le : Real.log z ≤ Real.log ((Real.log X) ^ 2 + 2) :=
    Real.log_le_log (by linarith) (by dsimp only [z]; linarith)
  have hs_ge : (1 / 4) * Real.log X / Real.log ((Real.log X) ^ 2 + 2) ≤ s_val :=
    div_le_div_of_nonneg_left (by positivity) hlogz_pos hlogz_le
  have hs_ge10 : 9 * (1 : ℝ) + 1 ≤ s_val := by linarith
  have hz_pow : z ^ s_val ≤ D := by
    rw [Real.rpow_def_of_pos (by linarith)]
    have heq : Real.log z * s_val = Real.log X * (1 / 4) := by dsimp only [s_val]; field_simp
    rw [heq, ← Real.rpow_def_of_pos hX_pos]
  have hD1 : 1 < D := by
    dsimp only [D]; rw [Real.rpow_def_of_pos hX_pos]; exact Real.one_lt_exp_iff.mpr (by positivity)
  have hpz : ∀ p ∈ W.primeFactors, (p : ℝ) < z := fun p hp ↦ by
    have : (p : ℝ) ≤ b := by exact_mod_cast (mem_primeFactors_siftProd.mp hp).2.1
    dsimp only [z]; linarith
  -- Lower sieve inequality: |Q(X)| ≥ ∑_{e ∣ W} λ_e^- * π(X; M*e, a_e)
  set P_M := (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ q.Prime ∧ q % M = u₀ % M
  have hsieve_sum :
      (∑ e ∈ W.divisors, Nat.betaSieveWeight false W D 10 e *
        (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ q.Prime ∧ q % M = u₀ % M ∧ e ∣ q - 1).card : ℝ)) ≤
      (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
          q.Prime ∧ q % M = u₀ % M ∧ (q - 1).Coprime W).card : ℝ) := by
    have hcard_ind :
        (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
            q.Prime ∧ q % M = u₀ % M ∧ (q - 1).Coprime W).card : ℝ) =
        ∑ q ∈ P_M, if (q - 1).Coprime W then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
      congr 1; congr 1; ext q; simp only [P_M, Finset.mem_filter]; tauto
    rw [hcard_ind]
    have hswap : (∑ e ∈ W.divisors, Nat.betaSieveWeight false W D 10 e *
          (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ q.Prime ∧ q % M = u₀ % M ∧ e ∣ q - 1).card : ℝ)) =
        ∑ q ∈ P_M, ∑ e ∈ ((q - 1).gcd W).divisors, Nat.betaSieveWeight false W D 10 e := by
      have hinner : ∀ e ∈ W.divisors,
          Nat.betaSieveWeight false W D 10 e *
            (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ q.Prime ∧ q % M = u₀ % M ∧ e ∣ q - 1).card : ℝ) =
          ∑ q ∈ P_M, if e ∣ q - 1 then Nat.betaSieveWeight false W D 10 e else 0 := by
        intro e _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 1; congr 1; congr 1; ext q; simp only [P_M, Finset.mem_filter]; tauto
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq1_ne : q - 1 ≠ 0 := by
        have := (Finset.mem_filter.mp hq).2.1.two_le; omega
      rw [← Finset.sum_filter]
      congr 1; ext e
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨⟨h2, h1⟩, Nat.gcd_ne_zero_right hW_pos.ne'⟩,
        fun ⟨⟨h2, h1⟩, _⟩ ↦ ⟨⟨h1, hW_pos.ne'⟩, h2⟩⟩
    rw [hswap]
    exact Finset.sum_le_sum fun q _ ↦ Nat.sum_divisors_gcd_betaSieveWeight_false_le hW_sq D 10 (q - 1)
  -- Separate main term and BV error term.
  have hmain_ge :
      (1 - δ') * (siftDensity M b / (M.totient : ℝ)) * TauCeti.Real.logIntegral X ≤
      ∑ e ∈ W.divisors, Nat.betaSieveWeight false W D 10 e *
        (TauCeti.Real.logIntegral X / ((M.totient : ℝ) * (e.totient : ℝ))) := by
    have hfactor : (∑ e ∈ W.divisors, Nat.betaSieveWeight false W D 10 e *
          (TauCeti.Real.logIntegral X / ((M.totient : ℝ) * (e.totient : ℝ)))) =
        (TauCeti.Real.logIntegral X / (M.totient : ℝ)) *
          ∑ e ∈ W.divisors, Nat.betaSieveWeight false W D (9 * 1 + 1) e * (1 / (e.totient : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ ↦ by norm_num; ring
    rw [hfactor]
    have hfl := Nat.le_sum_divisors_betaSieveWeight_false_mul hW_sq (hdim M b h2M) hz2 hpz hs_ge10 hz_pow
    have hprod_eq : (∏ p ∈ W.primeFactors, (1 - 1 / (p.totient : ℝ))) = siftDensity M b := by
      unfold siftDensity
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hpP := Nat.prime_of_mem_primeFactors hp
      rw [Nat.totient_prime hpP, Nat.cast_sub hpP.one_le, Nat.cast_one]
    rw [hprod_eq] at hfl
    have hexp_s : Real.exp (9 * 1 - s_val) * K ^ 10 ≤ δ' := by
      have : 9 * (1 : ℝ) - s_val ≤ 9 - (1 / 4) * Real.log X / Real.log ((Real.log X) ^ 2 + 2) := by linarith
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr this) (by positivity)).trans hexp_le
    have hlow1 : (1 - δ') * siftDensity M b ≤
        ∑ e ∈ W.divisors, Nat.betaSieveWeight false W D (9 * 1 + 1) e * (1 / (e.totient : ℝ)) :=
      (mul_le_mul_of_nonneg_right (by linarith) (siftDensity_pos h2M).le).trans hfl
    have hli_nn : 0 ≤ TauCeti.Real.logIntegral X / (M.totient : ℝ) :=
      div_nonneg (TauCeti.Real.logIntegral_nonneg hX2) hMt_pos.le
    calc (1 - δ') * (siftDensity M b / (M.totient : ℝ)) * TauCeti.Real.logIntegral X
        = (TauCeti.Real.logIntegral X / (M.totient : ℝ)) * ((1 - δ') * siftDensity M b) := by ring
      _ ≤ (TauCeti.Real.logIntegral X / (M.totient : ℝ)) *
            ∑ e ∈ W.divisors, Nat.betaSieveWeight false W D (9 * 1 + 1) e * (1 / (e.totient : ℝ)) :=
          mul_le_mul_of_nonneg_left hlow1 hli_nn
  have herr_sum :
      |∑ e ∈ W.divisors, Nat.betaSieveWeight false W D 10 e *
        ((((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ q.Prime ∧ q % M = u₀ % M ∧ e ∣ q - 1).card : ℝ) -
          TauCeti.Real.logIntegral X / ((M.totient : ℝ) * (e.totient : ℝ)))| ≤
      C_BV * X / (Real.log X) ^ 5 := by
    have hfilt : (∑ e ∈ W.divisors, Nat.betaSieveWeight false W D 10 e *
          ((((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ q.Prime ∧ q % M = u₀ % M ∧ e ∣ q - 1).card : ℝ) -
            TauCeti.Real.logIntegral X / ((M.totient : ℝ) * (e.totient : ℝ)))) =
        ∑ e ∈ W.divisors.filter (fun e : ℕ ↦ (e : ℝ) < D),
          Nat.betaSieveWeight false W D 10 e *
            ((((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ q.Prime ∧ q % M = u₀ % M ∧ e ∣ q - 1).card : ℝ) -
              TauCeti.Real.logIntegral X / ((M.totient : ℝ) * (e.totient : ℝ))) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hnot ↦ ?_
      have hge : D ≤ (e : ℝ) := not_lt.mp fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨he, hlt⟩)
      have hpD : ∀ p ∈ W.primeFactors, (p : ℝ) < D := fun p hp ↦
        (hpz p hp).trans_le (((Real.rpow_one z).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : (1 : ℝ) ≤ s_val))).trans hz_pow)
      rw [Nat.betaSieveWeight_false_eq_zero_of_le hW_pos.ne' hD1 (by norm_num) hpD hge, zero_mul]
    rw [hfilt]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ e ∈ W.divisors.filter (fun e : ℕ ↦ (e : ℝ) < D),
        |Nat.betaSieveWeight false W D 10 e *
          ((((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ q.Prime ∧ q % M = u₀ % M ∧ e ∣ q - 1).card : ℝ) -
            TauCeti.Real.logIntegral X / ((M.totient : ℝ) * (e.totient : ℝ)))| ≤
        Nat.maxPrimeCountingLiModErrorInterval X (M * e) := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨heW, _⟩
      have he1 : 1 ≤ e := Nat.pos_of_mem_divisors heW
      have hcop_eM : e.Coprime M := (siftProd_coprime M b).coprime_dvd_left (Nat.dvd_of_mem_divisors heW)
      rw [abs_mul]
      calc |Nat.betaSieveWeight false W D 10 e| * _
          ≤ 1 * Nat.maxPrimeCountingLiModErrorInterval X (M * e) :=
            mul_le_mul (Nat.abs_betaSieveWeight_le_one false W D 10 e)
              (abs_card_primes_mod_dvd_sub_logIntegral hM he1 hcop hcop_eM hX2)
              (abs_nonneg _) zero_le_one
        _ = Nat.maxPrimeCountingLiModErrorInterval X (M * e) := one_mul _
    refine (Finset.sum_le_sum hterm).trans ?_
    have hinj : Set.InjOn (fun e : ℕ ↦ M * e)
        ((W.divisors.filter (fun e : ℕ ↦ (e : ℝ) < D)) : Set ℕ) :=
      fun _ _ _ _ h ↦ mul_left_cancel₀ (by omega) h
    have hsub : (W.divisors.filter (fun e : ℕ ↦ (e : ℝ) < D)).image (fun e : ℕ ↦ M * e) ⊆
        Finset.Icc 1 ⌊X ^ ((1 : ℝ) / 3)⌋₊ := fun q hq ↦ by
      rcases Finset.mem_image.mp hq with ⟨e, he, rfl⟩
      rcases Finset.mem_filter.mp he with ⟨heW, heD⟩
      refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hM (Nat.pos_of_mem_divisors heW), Nat.le_floor ?_⟩
      push_cast
      exact (mul_le_mul_of_nonneg_left heD.le (Nat.cast_nonneg M)).trans hM_pow
    rw [← Finset.sum_image hinj]
    have hbvX := hBV X hX2
    have hpow5 : (Real.log X) ^ (5 : ℝ) = (Real.log X) ^ 5 := by norm_cast
    rw [hpow5] at hbvX
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
      Nat.maxPrimeCountingLiModErrorInterval_nonneg X _).trans hbvX
  have hdiff : (∑ e ∈ W.divisors, Nat.betaSieveWeight false W D 10 e *
        (TauCeti.Real.logIntegral X / ((M.totient : ℝ) * (e.totient : ℝ)))) -
      C_BV * X / (Real.log X) ^ 5 ≤
      ∑ e ∈ W.divisors, Nat.betaSieveWeight false W D 10 e *
        (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ q.Prime ∧ q % M = u₀ % M ∧ e ∣ q - 1).card : ℝ) := by
    have hsub_eq : (∑ e ∈ W.divisors, Nat.betaSieveWeight false W D 10 e *
          ((((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ q.Prime ∧ q % M = u₀ % M ∧ e ∣ q - 1).card : ℝ) -
            TauCeti.Real.logIntegral X / ((M.totient : ℝ) * (e.totient : ℝ)))) =
        (∑ e ∈ W.divisors, Nat.betaSieveWeight false W D 10 e *
          (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ q.Prime ∧ q % M = u₀ % M ∧ e ∣ q - 1).card : ℝ)) -
        (∑ e ∈ W.divisors, Nat.betaSieveWeight false W D 10 e *
          (TauCeti.Real.logIntegral X / ((M.totient : ℝ) * (e.totient : ℝ)))) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsub_eq] at herr_sum
    linarith [(abs_le.mp herr_sum).1]
  have hV_ge : cV / Real.log ((Real.log X) ^ 2) ≤ siftDensity M b :=
    (div_le_div_of_nonneg_left hcV.le (Real.log_pos (by exact_mod_cast (by omega : 1 < b)))
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < b)) hb_le)).trans (hVlow M b h2M hb3)
  have herr_V : C_BV * X / (Real.log X) ^ 5 ≤
      δ' * (siftDensity M b / (M.totient : ℝ)) * (X / Real.log X) := by
    refine herr_le.trans ?_
    have h1 : cV / (Real.log ((Real.log X) ^ 2) * (M.totient : ℝ)) ≤
        siftDensity M b / (M.totient : ℝ) := by
      rw [← div_div]
      exact div_le_div_of_nonneg_right hV_ge hMt_pos.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hδ'.le) (by positivity)
  have hprod_lo : (1 - δ') ^ 2 * (siftDensity M b / (M.totient : ℝ)) * (X / Real.log X) ≤
      (1 - δ') * (siftDensity M b / (M.totient : ℝ)) * TauCeti.Real.logIntegral X := by
    have := mul_le_mul_of_nonneg_left hli_lo
      (mul_nonneg (by linarith : 0 ≤ 1 - δ') (div_nonneg (siftDensity_pos (b := b) h2M).le hMt_pos.le))
    linarith
  have hcoeff : 1 - δ ≤ (1 - δ') ^ 2 - δ' := by
    have hδ'δ : δ' ≤ δ / 4 := min_le_left _ _
    have : 0 ≤ δ' ^ 2 := sq_nonneg δ'
    linarith
  have hcomb : (1 - δ) * (siftDensity M b / (M.totient : ℝ)) * (X / Real.log X) ≤
      ((1 - δ') ^ 2 - δ') * (siftDensity M b / (M.totient : ℝ)) * (X / Real.log X) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoeff (div_nonneg (siftDensity_pos (b := b) h2M).le hMt_pos.le))
      (by positivity)
  linarith

private lemma sifted_primes_log_sum_lower {M u₀ : ℕ} (hM : 1 ≤ M) (h2M : 2 ∣ M)
    (hcop : u₀.Coprime M) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop,
      let b := ⌊(Real.log X) ^ 2⌋₊
      (1 - δ) * (siftDensity M b / (M.totient : ℝ)) * X ≤
        ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun q : ℕ ↦
            q.Prime ∧ q % M = u₀ % M ∧ (q - 1).Coprime (siftProd M b)),
          Real.log ((q - 1 : ℕ) : ℝ) := by
  obtain ⟨cV, hcV, hVlow⟩ := siftDensity_lower
  have hMt_pos : (0 : ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr hM
  set δ₁ : ℝ := min (δ / 4) (1 / 4)
  have hδ₁ : 0 < δ₁ := lt_min (by positivity) (by norm_num)
  have h_aux : ∀ᶠ X : ℝ in atTop,
      Real.log (2 * (Real.log X) ^ 2) ≤ δ₁ * Real.log X ∧
      X / (Real.log X) ^ 2 ≤ δ₁ * (cV / (Real.log ((Real.log X) ^ 2) * (M.totient : ℝ))) * (X / Real.log X) ∧
      Real.exp 10 ≤ X := by
    have hll : Tendsto (fun X : ℝ ↦ Real.log (2 * (Real.log X) ^ 2) / Real.log X) atTop (𝓝 0) := by
      have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
      have h2 : Tendsto (fun X : ℝ ↦ 3 * (Real.log (Real.log X) / (Real.log X) ^ (1 : ℝ))) atTop (𝓝 0) := by
        simpa using (h1.comp Real.tendsto_log_atTop).const_mul 3
      refine squeeze_zero' ?_ ?_ h2
      · filter_upwards [eventually_gt_atTop (Real.exp 2)] with X hX
        have hlog : 2 < Real.log X := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hX
        exact div_nonneg (Real.log_nonneg (by nlinarith)) (by linarith)
      · filter_upwards [eventually_gt_atTop (Real.exp 4)] with X hX
        have hlog : 4 < Real.log X := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 4) hX
        have hle : 2 * (Real.log X) ^ 2 ≤ (Real.log X) ^ 3 := by nlinarith
        have hlog_le : Real.log (2 * (Real.log X) ^ 2) ≤ 3 * Real.log (Real.log X) := by
          have := Real.log_le_log (by nlinarith) hle
          rw [Real.log_pow] at this; push_cast at this; linarith
        rw [Real.rpow_one, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right hlog_le (by linarith)
    have hll2 : Tendsto (fun X : ℝ ↦ Real.log ((Real.log X) ^ 2) / Real.log X) atTop (𝓝 0) := by
      have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
      have h2 : Tendsto (fun X : ℝ ↦ 2 * (Real.log (Real.log X) / (Real.log X) ^ (1 : ℝ))) atTop (𝓝 0) := by
        simpa using (h1.comp Real.tendsto_log_atTop).const_mul 2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX
      have hlog : 1 < Real.log X := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hX
      rw [Real.log_pow, Real.rpow_one]; push_cast; ring
    filter_upwards [hll.eventually (eventually_lt_nhds hδ₁),
      hll2.eventually (eventually_lt_nhds (by positivity : 0 < δ₁ * cV / (M.totient : ℝ))),
      eventually_ge_atTop (Real.exp 10)] with X h1 h2 hexp10
    have hX_pos : 0 < X := (Real.exp_pos 10).trans_le hexp10
    have hlog10 : 10 ≤ Real.log X := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 10) hexp10
    have hlogb_pos : 0 < Real.log ((Real.log X) ^ 2) := Real.log_pos (by nlinarith)
    refine ⟨(div_lt_iff₀ (by linarith)).mp h1 |>.le, ?_, hexp10⟩
    have h2' : Real.log ((Real.log X) ^ 2) * (M.totient : ℝ) ≤ δ₁ * cV * Real.log X := by
      have := (div_lt_iff₀ (by linarith : 0 < Real.log X)).mp h2
      have := (lt_div_iff₀ hMt_pos).mp ((div_lt_iff₀ (by linarith : 0 < Real.log X)).mpr
        (by linarith : Real.log ((Real.log X) ^ 2) < δ₁ * cV / (M.totient : ℝ) * Real.log X))
      have hmul := mul_lt_mul_of_pos_right h2 hMt_pos
      have hsimp : δ₁ * cV / (M.totient : ℝ) * (M.totient : ℝ) = δ₁ * cV := by field_simp
      rw [hsimp, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)] at hmul
      exact hmul.le
    rw [show δ₁ * (cV / (Real.log ((Real.log X) ^ 2) * (M.totient : ℝ))) * (X / Real.log X) =
        (δ₁ * cV * X) / (Real.log ((Real.log X) ^ 2) * (M.totient : ℝ) * Real.log X) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have heq1 : X * (Real.log ((Real.log X) ^ 2) * (M.totient : ℝ) * Real.log X) =
        (Real.log ((Real.log X) ^ 2) * (M.totient : ℝ)) * (X * Real.log X) := by ring
    have heq2 : δ₁ * cV * X * (Real.log X) ^ 2 = (δ₁ * cV * Real.log X) * (X * Real.log X) := by ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_right h2' (by positivity)
  filter_upwards [sifted_primes_count_lower hM h2M hcop hδ₁, h_aux] with X hcnt haux
  rcases haux with ⟨hlog_small, hsmall_cut, hexp10⟩
  intro b
  have hX_pos : 0 < X := (Real.exp_pos 10).trans_le hexp10
  have hlog10 : 10 ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 10) hexp10
  have hb3 : 3 ≤ b := Nat.le_floor (by push_cast; nlinarith)
  have hb_le : (b : ℝ) ≤ (Real.log X) ^ 2 := Nat.floor_le (by positivity)
  set Q := (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
    q.Prime ∧ q % M = u₀ % M ∧ (q - 1).Coprime (siftProd M b)
  set Q_big := Q.filter fun q : ℕ ↦ X / (Real.log X) ^ 2 < (q : ℝ)
  set Q_small := Q.filter fun q : ℕ ↦ (q : ℝ) ≤ X / (Real.log X) ^ 2
  have hQ_small : (Q_small.card : ℝ) ≤ X / (Real.log X) ^ 2 := by
    have hsub : Q_small ⊆ Finset.Icc 1 ⌊X / (Real.log X) ^ 2⌋₊ := fun q hq ↦ by
      rcases Finset.mem_filter.mp hq with ⟨hqQ, hqle⟩
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hqQ).1).1, Nat.le_floor hqle⟩
    exact (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans_eq (by simp [Nat.card_Icc]))).trans
      (Nat.floor_le (by positivity))
  have hQ_split : Q.card ≤ Q_big.card + Q_small.card := by
    have hsub : Q ⊆ Q_big ∪ Q_small := fun q hq ↦ by
      rcases lt_or_ge (X / (Real.log X) ^ 2) (q : ℝ) with hgt | hle
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hgt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, hle⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hV_ge : cV / Real.log ((Real.log X) ^ 2) ≤ siftDensity M b :=
    (div_le_div_of_nonneg_left hcV.le (Real.log_pos (by exact_mod_cast (by omega : 1 < b)))
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < b)) hb_le)).trans (hVlow M b h2M hb3)
  have hsmall_V : X / (Real.log X) ^ 2 ≤
      δ₁ * (siftDensity M b / (M.totient : ℝ)) * (X / Real.log X) := by
    refine hsmall_cut.trans ?_
    have h1 : cV / (Real.log ((Real.log X) ^ 2) * (M.totient : ℝ)) ≤
        siftDensity M b / (M.totient : ℝ) := by
      rw [← div_div]; exact div_le_div_of_nonneg_right hV_ge hMt_pos.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hδ₁.le) (by positivity)
  have hbig_card : (1 - 2 * δ₁) * (siftDensity M b / (M.totient : ℝ)) * (X / Real.log X) ≤
      (Q_big.card : ℝ) := by
    have hsplitR : (Q.card : ℝ) ≤ (Q_big.card : ℝ) + (Q_small.card : ℝ) := by exact_mod_cast hQ_split
    linarith [hcnt, hQ_small, hsmall_V]
  have hlog_ge : ∀ q ∈ Q_big, (1 - δ₁) * Real.log X ≤ Real.log ((q - 1 : ℕ) : ℝ) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqQ, hqgt⟩
    have hq2 : 2 ≤ q := (Finset.mem_filter.mp hqQ).2.1.two_le
    have hq_sub : X / (2 * (Real.log X) ^ 2) ≤ ((q - 1 : ℕ) : ℝ) := by
      have hc : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
      rw [hc]
      have hhalf : (q : ℝ) / 2 ≤ (q : ℝ) - 1 := by
        have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
        linarith
      have : X / (2 * (Real.log X) ^ 2) = (X / (Real.log X) ^ 2) / 2 := by ring
      linarith
    have h1 := Real.log_le_log (by positivity) hq_sub
    rw [Real.log_div hX_pos.ne' (by positivity)] at h1
    linarith
  have hsum_ge : (Q_big.card : ℝ) * ((1 - δ₁) * Real.log X) ≤
      ∑ q ∈ Q, Real.log ((q - 1 : ℕ) : ℝ) := by
    have hsub_sum : (∑ q ∈ Q_big, Real.log ((q - 1 : ℕ) : ℝ)) ≤ ∑ q ∈ Q, Real.log ((q - 1 : ℕ) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q hq _ ↦ by
        have hq2 : 2 ≤ q := (Finset.mem_filter.mp hq).2.1.two_le
        exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q - 1))
    refine le_trans ?_ hsub_sum
    calc (Q_big.card : ℝ) * ((1 - δ₁) * Real.log X)
        = ∑ _q ∈ Q_big, ((1 - δ₁) * Real.log X) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ Q_big, Real.log ((q - 1 : ℕ) : ℝ) := Finset.sum_le_sum hlog_ge
  have h1δ₁ : 0 ≤ (1 - δ₁) * Real.log X :=
    mul_nonneg (by have : δ₁ ≤ 1 / 4 := min_le_right _ _; linarith) (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hbig_card h1δ₁
  have hsimp : (1 - 2 * δ₁) * (siftDensity M b / (M.totient : ℝ)) * (X / Real.log X) *
      ((1 - δ₁) * Real.log X) =
      ((1 - 2 * δ₁) * (1 - δ₁)) * (siftDensity M b / (M.totient : ℝ)) * X := by
    have : Real.log X ≠ 0 := by linarith
    field_simp
  have hcoeff : 1 - δ ≤ (1 - 2 * δ₁) * (1 - δ₁) := by
    have h1 : δ₁ ≤ δ / 4 := min_le_left _ _
    have h2 : 0 ≤ 2 * δ₁ ^ 2 := by positivity
    linarith
  have hfinal := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoeff (div_nonneg (siftDensity_pos (b := b) h2M).le hMt_pos.le)) hX_pos.le
  linarith [hsum_ge, hmul, hsimp, hfinal]

/-! ### 4. Step 2c: Small Primes $b < d \le X^{1/2 - 2\eta}$ via Upper Beta-Sieve + BV -/

private lemma small_primes_s_big {K η δ' : ℝ} (hK1 : 1 ≤ K) (hη : 0 < η) (hδ' : 0 < δ') :
    ∀ᶠ X : ℝ in atTop,
      10 ≤ η * Real.log X / Real.log ((Real.log X) ^ 2 + 2) ∧
      Real.exp (9 - η * Real.log X / Real.log ((Real.log X) ^ 2 + 2)) * K ^ 10 ≤ δ' := by
  have hK_pos : 0 < K := by linarith
  have hlim : Tendsto (fun X : ℝ ↦ Real.log ((Real.log X) ^ 2 + 2) / Real.log X) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun X : ℝ ↦ 3 * (Real.log (Real.log X) / (Real.log X) ^ (1 : ℝ))) atTop (𝓝 0) := by
      simpa using (h1.comp Real.tendsto_log_atTop).const_mul 3
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [eventually_gt_atTop (Real.exp 2)] with X hX
      have hlog : 2 < Real.log X := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) hX
      exact div_nonneg (Real.log_nonneg (by nlinarith)) (by linarith)
    · filter_upwards [eventually_gt_atTop (Real.exp 4)] with X hX
      have hlog : 4 < Real.log X := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 4) hX
      have hle : (Real.log X) ^ 2 + 2 ≤ (Real.log X) ^ 3 := by nlinarith
      have hlog_le : Real.log ((Real.log X) ^ 2 + 2) ≤ 3 * Real.log (Real.log X) := by
        have := Real.log_le_log (by nlinarith) hle
        rw [Real.log_pow] at this; push_cast at this; linarith
      rw [Real.rpow_one, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hlog_le (by linarith)
  set T : ℝ := max 10 (9 - Real.log (δ' / K ^ 10))
  have hT_pos : 0 < T := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  filter_upwards [hlim.eventually (eventually_lt_nhds (by positivity : 0 < η / T)),
    eventually_gt_atTop (Real.exp 4)] with X hX_lim hX
  have hlog4 : 4 < Real.log X := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 4) hX
  have hlogb_pos : 0 < Real.log ((Real.log X) ^ 2 + 2) := Real.log_pos (by nlinarith)
  have hdiv : T ≤ η * Real.log X / Real.log ((Real.log X) ^ 2 + 2) := by
    have h1 : Real.log ((Real.log X) ^ 2 + 2) < (η / T) * Real.log X :=
      (div_lt_iff₀ (by linarith)).mp hX_lim
    rw [le_div_iff₀ hlogb_pos]
    have h2 := mul_lt_mul_of_pos_left h1 hT_pos
    have hsimp : T * (η / T * Real.log X) = η * Real.log X := by field_simp
    linarith
  refine ⟨(le_max_left _ _).trans hdiv, ?_⟩
  have h9 : 9 - η * Real.log X / Real.log ((Real.log X) ^ 2 + 2) ≤ Real.log (δ' / K ^ 10) := by
    have := (le_max_right 10 _).trans hdiv; linarith
  have hexp := (Real.exp_le_exp.mpr h9).trans_eq (Real.exp_log (div_pos hδ' (pow_pos hK_pos 10)))
  exact (le_div_iff₀ (pow_pos hK_pos 10)).mp hexp

private lemma small_primes_aux {M : ℕ} (hM : 1 ≤ M) {η δ' cV C_M C_BV : ℝ}
    (hη : 0 < η) (hη_le : η ≤ 1 / 16) (hδ' : 0 < δ') (hcV : 0 < cV) (hC_BV : 0 < C_BV) :
    ∀ᶠ X : ℝ in atTop,
      (M : ℝ) ≤ (Real.log X) ^ 2 / 2 ∧
      (Real.log X) ^ 2 ≤ X ^ ((1 : ℝ) / 2 - 2 * η) ∧
      (M : ℝ) * X ^ ((1 : ℝ) / 2 - η) ≤ X ^ ((1 : ℝ) / 2 - η / 2) ∧
      C_M ≤ δ' * Real.log X ∧
      1 / ((Real.log X) ^ 2 / 2 - 1) ≤ δ' ∧
      Real.log X * (C_BV * X / (Real.log X) ^ 5) ≤
        δ' * (cV / (Real.log ((Real.log X) ^ 2) * (M.totient : ℝ))) * X ∧
      Real.exp 10 ≤ X := by
  have hMt_pos : (0 : ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr hM
  have hlog_pow := (isLittleO_log_rpow_rpow_atTop 2 (by linarith : (0 : ℝ) < 1 / 2 - 2 * η)).bound zero_lt_one
  have hM_pow := (tendsto_rpow_atTop (by positivity : (0 : ℝ) < η / 2)).eventually (eventually_ge_atTop (M : ℝ))
  filter_upwards [hlog_pow, hM_pow,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop
      (max (max 10 (2 * (M : ℝ) + 4)) (max (C_M / δ' + 1) (max (2 / δ' + 4) (C_BV * (M.totient : ℝ) * 2 / (δ' * cV) + 1))))),
    eventually_ge_atTop (Real.exp 10)] with X hlp hMp hlog_big hexp10
  have hX_pos : 0 < X := (Real.exp_pos 10).trans_le hexp10
  have hlog10 : 10 ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 10) hexp10
  have hM2 : 2 * (M : ℝ) + 4 ≤ Real.log X := (le_max_right 10 _).trans ((le_max_left _ _).trans hlog_big)
  have hCM : C_M / δ' + 1 ≤ Real.log X := (le_max_left _ _).trans ((le_max_right _ _).trans hlog_big)
  have hδinv : 2 / δ' + 4 ≤ Real.log X := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlog_big))
  have hCBV : C_BV * (M.totient : ℝ) * 2 / (δ' * cV) + 1 ≤ Real.log X :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hlog_big))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul] at hlp
  have hlp' : (Real.log X) ^ 2 ≤ X ^ ((1 : ℝ) / 2 - 2 * η) := by simpa [Real.rpow_two] using hlp
  have hlogb_le : Real.log ((Real.log X) ^ 2) ≤ 2 * Real.log X := by
    rw [Real.log_pow]; push_cast
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.log X)]
  have hlogb_pos : 0 < Real.log ((Real.log X) ^ 2) := Real.log_pos (by nlinarith)
  refine ⟨by nlinarith, hlp', ?_, ?_, ?_, ?_, hexp10⟩
  · calc (M : ℝ) * X ^ ((1 : ℝ) / 2 - η)
        ≤ X ^ (η / 2) * X ^ ((1 : ℝ) / 2 - η) :=
          mul_le_mul_of_nonneg_right hMp (Real.rpow_nonneg hX_pos.le _)
      _ = X ^ ((1 : ℝ) / 2 - η / 2) := by rw [← Real.rpow_add hX_pos]; ring_nf
  · have := (div_le_iff₀ hδ').mp (by linarith : C_M / δ' ≤ Real.log X); linarith
  · rw [div_le_iff₀ (by nlinarith)]
    have := (div_le_iff₀ hδ').mp (by linarith : 2 / δ' ≤ Real.log X)
    nlinarith
  · have h1 : C_BV * (M.totient : ℝ) * Real.log ((Real.log X) ^ 2) ≤ δ' * cV * (Real.log X) ^ 4 := by
      have h2 : C_BV * (M.totient : ℝ) * 2 ≤ δ' * cV * Real.log X := by
        have := (div_le_iff₀ (mul_pos hδ' hcV)).mp (by linarith : C_BV * (M.totient : ℝ) * 2 / (δ' * cV) ≤ Real.log X)
        linarith
      have hsq : 1 ≤ (Real.log X) ^ 2 := by nlinarith
      have h3 : (Real.log X) ^ 2 ≤ (Real.log X) ^ 4 := by
        calc (Real.log X) ^ 2 = (Real.log X) ^ 2 * 1 := (mul_one _).symm
          _ ≤ (Real.log X) ^ 2 * (Real.log X) ^ 2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
          _ = (Real.log X) ^ 4 := by ring
      calc C_BV * (M.totient : ℝ) * Real.log ((Real.log X) ^ 2)
          ≤ C_BV * (M.totient : ℝ) * (2 * Real.log X) := mul_le_mul_of_nonneg_left hlogb_le (by positivity)
        _ = (C_BV * (M.totient : ℝ) * 2) * Real.log X := by ring
        _ ≤ (δ' * cV * Real.log X) * Real.log X := mul_le_mul_of_nonneg_right h2 (by linarith)
        _ = δ' * cV * (Real.log X) ^ 2 := by ring
        _ ≤ δ' * cV * (Real.log X) ^ 4 := mul_le_mul_of_nonneg_left h3 (by positivity)
    have hlne : Real.log X ≠ 0 := by linarith
    rw [show Real.log X * (C_BV * X / (Real.log X) ^ 5) = (C_BV * X) / (Real.log X) ^ 4 by field_simp,
      show δ' * (cV / (Real.log ((Real.log X) ^ 2) * (M.totient : ℝ))) * X =
          (δ' * cV * X) / (Real.log ((Real.log X) ^ 2) * (M.totient : ℝ)) by ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have heq1 : C_BV * X * (Real.log ((Real.log X) ^ 2) * (M.totient : ℝ)) =
        (C_BV * (M.totient : ℝ) * Real.log ((Real.log X) ^ 2)) * X := by ring
    have heq2 : δ' * cV * X * (Real.log X) ^ 4 = (δ' * cV * (Real.log X) ^ 4) * X := by ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_right h1 hX_pos.le

private lemma small_primes_bv_double {M b : ℕ} (hM : 1 ≤ M) {η C_BV X : ℝ}
    (hX_pos : 0 < X)
    (hM_pow : (M : ℝ) * X ^ ((1 : ℝ) / 2 - η) ≤ X ^ ((1 : ℝ) / 2 - η / 2))
    (hBV : ∑ q ∈ Finset.Icc 1 ⌊X ^ ((1 : ℝ) / 2 - η / 2)⌋₊,
        Nat.maxPrimeCountingLiModErrorInterval X q ≤ C_BV * X / (Real.log X) ^ (5 : ℝ)) :
    (∑ d ∈ (Finset.Icc 1 ⌊X ^ ((1 : ℝ) / 2 - 2 * η)⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ b < d),
      ∑ e ∈ (siftProd M b).divisors.filter (fun e : ℕ ↦ (e : ℝ) < X ^ η),
        Nat.maxPrimeCountingLiModErrorInterval X (M * (d * e))) ≤
    C_BV * X / (Real.log X) ^ 5 := by
  set W := siftProd M b
  have hW_pos : 0 < W := siftProd_pos M b
  set S_d := (Finset.Icc 1 ⌊X ^ ((1 : ℝ) / 2 - 2 * η)⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ b < d)
  set E_D := W.divisors.filter (fun e : ℕ ↦ (e : ℝ) < X ^ η)
  set SE := S_d ×ˢ E_D
  rw [← Finset.sum_product']
  have hinj : Set.InjOn (fun x : ℕ × ℕ ↦ M * (x.1 * x.2)) (SE : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy; dsimp only at hxy
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hx) with ⟨hx1, hx2⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp hy) with ⟨hy1, hy2⟩
    have hxP := (Finset.mem_filter.mp hx1).2.1
    have hxb := (Finset.mem_filter.mp hx1).2.2
    have hyP := (Finset.mem_filter.mp hy1).2.1
    have hyb := (Finset.mem_filter.mp hy1).2.2
    have hxe := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hx2).1
    have hye := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hy2).1
    have hcancel : x.1 * x.2 = y.1 * y.2 := mul_left_cancel₀ (by omega) hxy
    have hdvd : x.1 ∣ y.1 * y.2 := ⟨x.2, hcancel.symm⟩
    have hx1_eq : x.1 = y.1 := by
      rcases hxP.dvd_mul.mp hdvd with h1 | h2
      · exact (Nat.prime_dvd_prime_iff_eq hxP hyP).mp h1
      · exfalso
        have hle := (mem_primeFactors_siftProd.mp
          (Nat.mem_primeFactors.mpr ⟨hxP, h2.trans hye, hW_pos.ne'⟩)).2.1
        omega
    exact Prod.ext hx1_eq (mul_left_cancel₀ hxP.ne_zero (hx1_eq ▸ hcancel))
  have hsub : SE.image (fun x : ℕ × ℕ ↦ M * (x.1 * x.2)) ⊆
      Finset.Icc 1 ⌊X ^ ((1 : ℝ) / 2 - η / 2)⌋₊ := fun q hq ↦ by
    rcases Finset.mem_image.mp hq with ⟨⟨d, e⟩, hde, rfl⟩
    rcases Finset.mem_product.mp hde with ⟨hd, he⟩
    refine Finset.mem_Icc.mpr ⟨Nat.mul_pos hM (Nat.mul_pos (Finset.mem_filter.mp hd).2.1.pos
      (Nat.pos_of_mem_divisors (Finset.mem_filter.mp he).1)), Nat.le_floor ?_⟩
    have hd_le : (d : ℝ) ≤ X ^ ((1 : ℝ) / 2 - 2 * η) :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2).trans
        (Nat.floor_le (by positivity))
    have he_le : (e : ℝ) ≤ X ^ η := (Finset.mem_filter.mp he).2.le
    push_cast
    calc (M : ℝ) * ((d : ℝ) * (e : ℝ))
        ≤ (M : ℝ) * (X ^ ((1 : ℝ) / 2 - 2 * η) * X ^ η) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hd_le he_le (Nat.cast_nonneg e) (by positivity))
            (Nat.cast_nonneg M)
      _ = (M : ℝ) * X ^ ((1 : ℝ) / 2 - η) := by
          rw [← Real.rpow_add hX_pos]; ring_nf
      _ ≤ X ^ ((1 : ℝ) / 2 - η / 2) := hM_pow
  change (∑ x ∈ SE, Nat.maxPrimeCountingLiModErrorInterval X (M * (x.1 * x.2))) ≤ _
  rw [← Finset.sum_image hinj]
  have hpow5 : (Real.log X) ^ (5 : ℝ) = (Real.log X) ^ 5 := by norm_cast
  rw [hpow5] at hBV
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
    Nat.maxPrimeCountingLiModErrorInterval_nonneg X _).trans hBV

private lemma small_primes_pointwise {M u₀ b d : ℕ} (hM : 1 ≤ M) (hcop : u₀.Coprime M)
    (hMb : M ≤ b) (hdP : d.Prime) (hbd : b < d) {δ' D X : ℝ}
    (hX2 : 2 ≤ X) (hD1 : 1 < D)
    (hfl_upper : (∑ e ∈ (siftProd M b).divisors,
        Nat.betaSieveWeight true (siftProd M b) D 10 e * (1 / (e.totient : ℝ))) ≤
      (1 + δ') * siftDensity M b) :
    (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
        q.Prime ∧ q % M = u₀ % M ∧ d ∣ q - 1 ∧ (q - 1).Coprime (siftProd M b)).card : ℝ) ≤
      (1 + δ') * (siftDensity M b / ((M.totient : ℝ) * ((d : ℝ) - 1))) * TauCeti.Real.logIntegral X +
      ∑ e ∈ (siftProd M b).divisors.filter (fun e : ℕ ↦ (e : ℝ) < D),
        Nat.maxPrimeCountingLiModErrorInterval X (M * (d * e)) := by
  set W := siftProd M b
  have hW_sq : Squarefree W := siftProd_squarefree M b
  have hW_pos : 0 < W := siftProd_pos M b
  have hMt_pos : (0 : ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr hM
  have hcop_dM : d.Coprime M := hdP.coprime_iff_not_dvd.mpr fun h ↦
    (show M < d by omega).not_ge (Nat.le_of_dvd hM h)
  have hcop_dW : d.Coprime W := hdP.coprime_iff_not_dvd.mpr fun h ↦ by
    have hle := (mem_primeFactors_siftProd.mp (Nat.mem_primeFactors.mpr ⟨hdP, h, hW_pos.ne'⟩)).2.1
    omega
  set P_Md := (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ q.Prime ∧ q % M = u₀ % M ∧ d ∣ q - 1
  have hcard_le :
      (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
          q.Prime ∧ q % M = u₀ % M ∧ d ∣ q - 1 ∧ (q - 1).Coprime W).card : ℝ) ≤
      ∑ e ∈ W.divisors, Nat.betaSieveWeight true W D 10 e *
        (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
            q.Prime ∧ q % M = u₀ % M ∧ d * e ∣ q - 1).card : ℝ) := by
    have hcard_ind :
        (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
            q.Prime ∧ q % M = u₀ % M ∧ d ∣ q - 1 ∧ (q - 1).Coprime W).card : ℝ) =
        ∑ q ∈ P_Md, if (q - 1).Coprime W then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]; congr 1; congr 1; ext q; simp only [P_Md, Finset.mem_filter]; tauto
    rw [hcard_ind]
    have hswap : (∑ e ∈ W.divisors, Nat.betaSieveWeight true W D 10 e *
          (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
              q.Prime ∧ q % M = u₀ % M ∧ d * e ∣ q - 1).card : ℝ)) =
        ∑ q ∈ P_Md, ∑ e ∈ ((q - 1).gcd W).divisors, Nat.betaSieveWeight true W D 10 e := by
      have hinner : ∀ e ∈ W.divisors,
          Nat.betaSieveWeight true W D 10 e *
            (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
                q.Prime ∧ q % M = u₀ % M ∧ d * e ∣ q - 1).card : ℝ) =
          ∑ q ∈ P_Md, if e ∣ q - 1 then Nat.betaSieveWeight true W D 10 e else 0 := by
        intro e he
        have hcop_de : d.Coprime e := hcop_dW.coprime_dvd_right (Nat.dvd_of_mem_divisors he)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 1; congr 1; congr 1; ext q; simp only [P_Md, Finset.mem_filter]
        exact ⟨fun ⟨hI, hP, hM', hde⟩ ↦ ⟨⟨hI, hP, hM', (dvd_mul_right d e).trans hde⟩,
          (dvd_mul_left e d).trans hde⟩,
          fun ⟨⟨hI, hP, hM', hd'⟩, he'⟩ ↦ ⟨hI, hP, hM', hcop_de.mul_dvd_of_dvd_of_dvd hd' he'⟩⟩
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← Finset.sum_filter]
      congr 1; ext e
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨⟨h2, h1⟩, Nat.gcd_ne_zero_right hW_pos.ne'⟩,
        fun ⟨⟨h2, h1⟩, _⟩ ↦ ⟨⟨h1, hW_pos.ne'⟩, h2⟩⟩
    rw [hswap]
    exact Finset.sum_le_sum fun q _ ↦ Nat.le_sum_divisors_gcd_betaSieveWeight_true hW_sq D 10 (q - 1)
  have hmain_d :
      (∑ e ∈ W.divisors, Nat.betaSieveWeight true W D 10 e *
        (TauCeti.Real.logIntegral X / ((M.totient : ℝ) * ((d * e).totient : ℝ)))) ≤
      (1 + δ') * (siftDensity M b / ((M.totient : ℝ) * ((d : ℝ) - 1))) * TauCeti.Real.logIntegral X := by
    have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hdP.two_le
      linarith
    have hrew : (∑ e ∈ W.divisors, Nat.betaSieveWeight true W D 10 e *
          (TauCeti.Real.logIntegral X / ((M.totient : ℝ) * ((d * e).totient : ℝ)))) =
        (TauCeti.Real.logIntegral X / ((M.totient : ℝ) * ((d : ℝ) - 1))) *
          ∑ e ∈ W.divisors, Nat.betaSieveWeight true W D 10 e * (1 / (e.totient : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e he ↦ ?_
      have hcop_de : d.Coprime e := hcop_dW.coprime_dvd_right (Nat.dvd_of_mem_divisors he)
      have he_pos : (0 : ℝ) < e.totient := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_mem_divisors he)
      rw [Nat.totient_mul hcop_de, Nat.totient_prime hdP, Nat.cast_mul, Nat.cast_sub hdP.one_le, Nat.cast_one]
      field_simp
    rw [hrew]
    have hli_nn : 0 ≤ TauCeti.Real.logIntegral X / ((M.totient : ℝ) * ((d : ℝ) - 1)) :=
      div_nonneg (TauCeti.Real.logIntegral_nonneg hX2) (mul_pos hMt_pos hd1_pos).le
    exact (mul_le_mul_of_nonneg_left hfl_upper hli_nn).trans_eq (by ring)
  have herr_d :
      (∑ e ∈ W.divisors, Nat.betaSieveWeight true W D 10 e *
        ((((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
            q.Prime ∧ q % M = u₀ % M ∧ d * e ∣ q - 1).card : ℝ) -
          TauCeti.Real.logIntegral X / ((M.totient : ℝ) * ((d * e).totient : ℝ)))) ≤
      ∑ e ∈ W.divisors.filter (fun e : ℕ ↦ (e : ℝ) < D),
        Nat.maxPrimeCountingLiModErrorInterval X (M * (d * e)) := by
    have hfilt : (∑ e ∈ W.divisors, Nat.betaSieveWeight true W D 10 e *
          ((((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
              q.Prime ∧ q % M = u₀ % M ∧ d * e ∣ q - 1).card : ℝ) -
            TauCeti.Real.logIntegral X / ((M.totient : ℝ) * ((d * e).totient : ℝ)))) =
        ∑ e ∈ W.divisors.filter (fun e : ℕ ↦ (e : ℝ) < D),
          Nat.betaSieveWeight true W D 10 e *
            ((((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
                q.Prime ∧ q % M = u₀ % M ∧ d * e ∣ q - 1).card : ℝ) -
              TauCeti.Real.logIntegral X / ((M.totient : ℝ) * ((d * e).totient : ℝ))) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hnot ↦ ?_
      have hge : D ≤ (e : ℝ) := not_lt.mp fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨he, hlt⟩)
      rw [Nat.betaSieveWeight_true_eq_zero_of_le hD1 (by norm_num) hge, zero_mul]
    rw [hfilt]
    refine Finset.sum_le_sum fun e he ↦ ?_
    rcases Finset.mem_filter.mp he with ⟨heW, _⟩
    have hcop_deM : (d * e).Coprime M :=
      hcop_dM.mul_left ((siftProd_coprime M b).coprime_dvd_left (Nat.dvd_of_mem_divisors heW))
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    calc |Nat.betaSieveWeight true W D 10 e| * _
        ≤ 1 * Nat.maxPrimeCountingLiModErrorInterval X (M * (d * e)) :=
          mul_le_mul (Nat.abs_betaSieveWeight_le_one true W D 10 e)
            (abs_card_primes_mod_dvd_sub_logIntegral hM
              (Nat.mul_pos hdP.pos (Nat.pos_of_mem_divisors heW)) hcop hcop_deM hX2)
            (abs_nonneg _) zero_le_one
      _ = Nat.maxPrimeCountingLiModErrorInterval X (M * (d * e)) := one_mul _
  have hsplit_d : (∑ e ∈ W.divisors, Nat.betaSieveWeight true W D 10 e *
        (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
            q.Prime ∧ q % M = u₀ % M ∧ d * e ∣ q - 1).card : ℝ)) =
      (∑ e ∈ W.divisors, Nat.betaSieveWeight true W D 10 e *
        (TauCeti.Real.logIntegral X / ((M.totient : ℝ) * ((d * e).totient : ℝ)))) +
      (∑ e ∈ W.divisors, Nat.betaSieveWeight true W D 10 e *
        ((((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
            q.Prime ∧ q % M = u₀ % M ∧ d * e ∣ q - 1).card : ℝ) -
          TauCeti.Real.logIntegral X / ((M.totient : ℝ) * ((d * e).totient : ℝ)))) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun e _ ↦ by ring
  linarith only [hcard_le, hsplit_d, hmain_d, herr_d]

private lemma small_primes_log_sum_upper {M u₀ : ℕ} (hM : 1 ≤ M) (h2M : 2 ∣ M)
    (hcop : u₀.Coprime M) {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 16) :
    ∀ᶠ X : ℝ in atTop,
      let b := ⌊(Real.log X) ^ 2⌋₊
      (∑ d ∈ (Finset.Icc 1 ⌊X ^ ((1 : ℝ) / 2 - 2 * η)⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ b < d),
        Real.log (d : ℝ) *
          (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
              q.Prime ∧ q % M = u₀ % M ∧ d ∣ q - 1 ∧ (q - 1).Coprime (siftProd M b)).card : ℝ)) ≤
        (1 / 2 - η) * (siftDensity M b / (M.totient : ℝ)) * X := by
  obtain ⟨K, hK1, hdim⟩ := exists_isOneSidedSieveDimension_inv_totient
  obtain ⟨cV, hcV, hVlow⟩ := siftDensity_lower
  obtain ⟨C_M, hC_M, hMert⟩ := mertens_first_interval_upper
  obtain ⟨C_BV, hC_BV, hBV⟩ := (Nat.elliottHalberstamAt_iff _).mp
    (Nat.elliottHalberstamAt_of_lt_half (ϑ := 1 / 2 - η / 2) (by linarith)) 5 (by norm_num)
  have hMt_pos : (0 : ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr hM
  set δ' : ℝ := η / 8
  have hδ' : 0 < δ' := by positivity
  filter_upwards [logIntegral_asymptotic_bounds hδ', small_primes_s_big hK1 hη hδ',
    small_primes_aux (C_M := C_M) hM hη hη_le hδ' hcV hC_BV] with X hli hs haux
  rcases hli with ⟨_, hli_hi⟩
  rcases hs with ⟨_, hexp_le⟩
  rcases haux with ⟨hMb_R, hb_pow, hM_pow, hCM, hinv_b, herr_X, hexp10⟩
  intro b
  have hX_pos : 0 < X := (Real.exp_pos 10).trans_le hexp10
  have hX2 : 2 ≤ X := (Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 10))).trans hexp10
  have hlog10 : 10 ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 10) hexp10
  have hb3 : 3 ≤ b := Nat.le_floor (by push_cast; nlinarith)
  have hb_le : (b : ℝ) ≤ (Real.log X) ^ 2 := Nat.floor_le (by positivity)
  have hb_ge : (Real.log X) ^ 2 / 2 ≤ (b : ℝ) := by
    have := Nat.lt_floor_add_one ((Real.log X) ^ 2); nlinarith
  have hMb : M ≤ b := Nat.le_floor (by linarith)
  set W := siftProd M b
  set D : ℝ := X ^ η
  set z : ℝ := (b : ℝ) + 1
  set s_val : ℝ := η * Real.log X / Real.log z
  have hW_sq : Squarefree W := siftProd_squarefree M b
  have hW_pos : 0 < W := siftProd_pos M b
  have hz2 : 2 ≤ z := by
    dsimp only [z]
    have : (3 : ℝ) ≤ b := by exact_mod_cast hb3
    linarith
  have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
  have hlogz_le : Real.log z ≤ Real.log ((Real.log X) ^ 2 + 2) :=
    Real.log_le_log (by linarith) (by dsimp only [z]; linarith)
  have hs_ge : η * Real.log X / Real.log ((Real.log X) ^ 2 + 2) ≤ s_val :=
    div_le_div_of_nonneg_left (by positivity) hlogz_pos hlogz_le
  have hs_ge10 : 9 * (1 : ℝ) + 1 ≤ s_val := by linarith
  have hz_pow : z ^ s_val ≤ D := by
    rw [Real.rpow_def_of_pos (by linarith)]
    have heq : Real.log z * s_val = Real.log X * η := by dsimp only [s_val]; field_simp
    rw [heq, ← Real.rpow_def_of_pos hX_pos]
  have hD1 : 1 < D := by
    dsimp only [D]; rw [Real.rpow_def_of_pos hX_pos]; exact Real.one_lt_exp_iff.mpr (by positivity)
  have hpz : ∀ p ∈ W.primeFactors, (p : ℝ) < z := fun p hp ↦ by
    have : (p : ℝ) ≤ b := by exact_mod_cast (mem_primeFactors_siftProd.mp hp).2.1
    dsimp only [z]; linarith
  have hfl_upper : (∑ e ∈ W.divisors, Nat.betaSieveWeight true W D 10 e * (1 / (e.totient : ℝ))) ≤
      (1 + δ') * siftDensity M b := by
    have hfl := Nat.sum_divisors_betaSieveWeight_true_mul_le hW_sq (hdim M b h2M) hz2 hpz hs_ge10 hz_pow
    have hprod_eq : (∏ p ∈ W.primeFactors, (1 - 1 / (p.totient : ℝ))) = siftDensity M b := by
      unfold siftDensity
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hpP := Nat.prime_of_mem_primeFactors hp
      rw [Nat.totient_prime hpP, Nat.cast_sub hpP.one_le, Nat.cast_one]
    rw [hprod_eq, show (9 : ℝ) * 1 + 1 = 10 by norm_num] at hfl
    have hexp_s : Real.exp (9 * 1 - s_val) * K ^ 10 ≤ δ' := by
      have : 9 * (1 : ℝ) - s_val ≤ 9 - η * Real.log X / Real.log ((Real.log X) ^ 2 + 2) := by linarith
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr this) (by positivity)).trans hexp_le
    exact hfl.trans (mul_le_mul_of_nonneg_right (by linarith) (siftDensity_pos h2M).le)
  set S_d := (Finset.Icc 1 ⌊X ^ ((1 : ℝ) / 2 - 2 * η)⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ b < d)
  -- For each d ∈ S_d, apply upper beta sieve on W.
  have hpoint : ∀ d ∈ S_d,
      (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
          q.Prime ∧ q % M = u₀ % M ∧ d ∣ q - 1 ∧ (q - 1).Coprime W).card : ℝ) ≤
        (1 + δ') * (siftDensity M b / ((M.totient : ℝ) * ((d : ℝ) - 1))) * TauCeti.Real.logIntegral X +
        ∑ e ∈ W.divisors.filter (fun e : ℕ ↦ (e : ℝ) < D),
          Nat.maxPrimeCountingLiModErrorInterval X (M * (d * e)) := fun d hd ↦
    small_primes_pointwise hM hcop hMb (Finset.mem_filter.mp hd).2.1
      (Finset.mem_filter.mp hd).2.2 hX2 hD1 hfl_upper
  -- Multiply by log d and sum over d ∈ S_d.
  have hsum_le :
      (∑ d ∈ S_d, Real.log (d : ℝ) *
        (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
            q.Prime ∧ q % M = u₀ % M ∧ d ∣ q - 1 ∧ (q - 1).Coprime W).card : ℝ)) ≤
      (1 + δ') * (siftDensity M b / (M.totient : ℝ)) * TauCeti.Real.logIntegral X *
        (∑ d ∈ S_d, Real.log (d : ℝ) / ((d : ℝ) - 1)) +
      Real.log X * ∑ d ∈ S_d, ∑ e ∈ W.divisors.filter (fun e : ℕ ↦ (e : ℝ) < D),
        Nat.maxPrimeCountingLiModErrorInterval X (M * (d * e)) := by
    have h1 : (∑ d ∈ S_d, Real.log (d : ℝ) *
          (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
              q.Prime ∧ q % M = u₀ % M ∧ d ∣ q - 1 ∧ (q - 1).Coprime W).card : ℝ)) ≤
        ∑ d ∈ S_d, Real.log (d : ℝ) *
          ((1 + δ') * (siftDensity M b / ((M.totient : ℝ) * ((d : ℝ) - 1))) * TauCeti.Real.logIntegral X +
            ∑ e ∈ W.divisors.filter (fun e : ℕ ↦ (e : ℝ) < D),
              Nat.maxPrimeCountingLiModErrorInterval X (M * (d * e))) :=
      Finset.sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_left (hpoint d hd)
        (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hd).2.1.one_le))
    refine h1.trans ?_
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hmain_eq : (∑ d ∈ S_d, Real.log (d : ℝ) *
          ((1 + δ') * (siftDensity M b / ((M.totient : ℝ) * ((d : ℝ) - 1))) * TauCeti.Real.logIntegral X)) =
        (1 + δ') * (siftDensity M b / (M.totient : ℝ)) * TauCeti.Real.logIntegral X *
          (∑ d ∈ S_d, Real.log (d : ℝ) / ((d : ℝ) - 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ d := by exact_mod_cast (Finset.mem_filter.mp hd).2.1.two_le
        linarith
      field_simp
    have herr_log : (∑ d ∈ S_d, Real.log (d : ℝ) *
          ∑ e ∈ W.divisors.filter (fun e : ℕ ↦ (e : ℝ) < D),
            Nat.maxPrimeCountingLiModErrorInterval X (M * (d * e))) ≤
        Real.log X * ∑ d ∈ S_d, ∑ e ∈ W.divisors.filter (fun e : ℕ ↦ (e : ℝ) < D),
          Nat.maxPrimeCountingLiModErrorInterval X (M * (d * e)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd ↦ mul_le_mul_of_nonneg_right ?_
        (Finset.sum_nonneg fun e _ ↦ Nat.maxPrimeCountingLiModErrorInterval_nonneg X _)
      have hd_le : (d : ℝ) ≤ X :=
        ((Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2).trans
          (Nat.floor_le (by positivity))).trans
          ((Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith : (1 : ℝ) / 2 - 2 * η ≤ 1)).trans_eq
            (Real.rpow_one X))
      exact Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_filter.mp hd).2.1.pos) hd_le
    linarith
  -- Bound Mertens main sum over S_d:
  have hmert_Sd : (∑ d ∈ S_d, Real.log (d : ℝ) / ((d : ℝ) - 1)) ≤
      (1 + δ') * ((1 / 2 - 2 * η + δ') * Real.log X) := by
    have hS_eq : S_d = (Finset.Icc 1 ⌊X ^ ((1 : ℝ) / 2 - 2 * η)⌋₊).filter
        (fun d : ℕ ↦ d.Prime ∧ (b : ℝ) < (d : ℝ)) := by
      ext d; simp only [S_d, Finset.mem_filter, Nat.cast_lt]
    rw [hS_eq]
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 2 ≤ b)
    have hhm := hMert (b : ℝ) (X ^ ((1 : ℝ) / 2 - 2 * η)) hb2 (hb_le.trans hb_pow)
    refine hhm.trans ?_
    have hlog_div : Real.log (X ^ ((1 : ℝ) / 2 - 2 * η) / (b : ℝ)) ≤ (1 / 2 - 2 * η) * Real.log X := by
      rw [Real.log_div (by positivity) (by linarith), Real.log_rpow hX_pos]
      linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ b)]
    have h1b : 1 / ((b : ℝ) - 1) ≤ δ' :=
      (one_div_le_one_div_of_le (by nlinarith) (by linarith)).trans hinv_b
    exact mul_le_mul (by linarith) (by linarith)
      (by have : 0 ≤ Real.log (X ^ ((1 : ℝ) / 2 - 2 * η) / (b : ℝ)) :=
            Real.log_nonneg ((one_le_div (by linarith)).mpr (hb_le.trans hb_pow))
          linarith)
      (by positivity)
  -- Bound BV double error sum via injectivity of (d, e) ↦ M * (d * e):
  have hbv_double :
      (∑ d ∈ S_d, ∑ e ∈ W.divisors.filter (fun e : ℕ ↦ (e : ℝ) < D),
        Nat.maxPrimeCountingLiModErrorInterval X (M * (d * e))) ≤
      C_BV * X / (Real.log X) ^ 5 :=
    small_primes_bv_double (b := b) hM hX_pos hM_pow (hBV X hX2)
  -- Combine main and error terms.
  have hV_ge : cV / Real.log ((Real.log X) ^ 2) ≤ siftDensity M b :=
    (div_le_div_of_nonneg_left hcV.le (Real.log_pos (by exact_mod_cast (by omega : 1 < b)))
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < b)) hb_le)).trans (hVlow M b h2M hb3)
  have herr_V : Real.log X * (C_BV * X / (Real.log X) ^ 5) ≤
      δ' * (siftDensity M b / (M.totient : ℝ)) * X := by
    refine herr_X.trans ?_
    have h1 : cV / (Real.log ((Real.log X) ^ 2) * (M.totient : ℝ)) ≤
        siftDensity M b / (M.totient : ℝ) := by
      rw [← div_div]; exact div_le_div_of_nonneg_right hV_ge hMt_pos.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hδ'.le) hX_pos.le
  have hmain_comb :
      (1 + δ') * (siftDensity M b / (M.totient : ℝ)) * TauCeti.Real.logIntegral X *
        (∑ d ∈ S_d, Real.log (d : ℝ) / ((d : ℝ) - 1)) ≤
      ((1 + δ') ^ 3 * (1 / 2 - 2 * η + δ')) * (siftDensity M b / (M.totient : ℝ)) * X := by
    have h1 : TauCeti.Real.logIntegral X * (∑ d ∈ S_d, Real.log (d : ℝ) / ((d : ℝ) - 1)) ≤
        ((1 + δ') * (X / Real.log X)) * ((1 + δ') * ((1 / 2 - 2 * η + δ') * Real.log X)) :=
      mul_le_mul hli_hi hmert_Sd
        (Finset.sum_nonneg fun d hd ↦ div_nonneg
          (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hd).2.1.one_le))
          (by
            have : (2 : ℝ) ≤ d := by exact_mod_cast (Finset.mem_filter.mp hd).2.1.two_le
            linarith))
        (by positivity)
    have hsimp : ((1 + δ') * (X / Real.log X)) * ((1 + δ') * ((1 / 2 - 2 * η + δ') * Real.log X)) =
        (1 + δ') ^ 2 * (1 / 2 - 2 * η + δ') * X := by
      have : Real.log X ≠ 0 := by linarith
      field_simp
    rw [hsimp] at h1
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg (by positivity : 0 ≤ 1 + δ') (div_nonneg (siftDensity_pos (b := b) h2M).le hMt_pos.le))
    have hL : (1 + δ') * (siftDensity M b / (M.totient : ℝ)) *
        (TauCeti.Real.logIntegral X * ∑ d ∈ S_d, Real.log (d : ℝ) / ((d : ℝ) - 1)) =
        (1 + δ') * (siftDensity M b / (M.totient : ℝ)) * TauCeti.Real.logIntegral X *
          ∑ d ∈ S_d, Real.log (d : ℝ) / ((d : ℝ) - 1) := by ring
    have hR : (1 + δ') * (siftDensity M b / (M.totient : ℝ)) *
        ((1 + δ') ^ 2 * (1 / 2 - 2 * η + δ') * X) =
        (1 + δ') ^ 3 * (1 / 2 - 2 * η + δ') * (siftDensity M b / (M.totient : ℝ)) * X := by ring
    linarith only [h2, hL, hR]
  have hcoeff : (1 + δ') ^ 3 * (1 / 2 - 2 * η + δ') + δ' ≤ 1 / 2 - η := by
    dsimp only [δ']
    have h2 : 0 ≤ η ^ 2 := sq_nonneg η
    have h3 : 0 ≤ η ^ 3 := pow_nonneg hη.le 3
    have h4 : 0 ≤ η ^ 4 := pow_nonneg hη.le 4
    have hexp : (1 + η / 8) ^ 3 * (1 / 2 - 2 * η + η / 8) + η / 8 =
        1 / 2 - (25 / 16) * η - (87 / 128) * η ^ 2 - (89 / 1024) * η ^ 3 - (15 / 4096) * η ^ 4 := by ring
    linarith only [hη, h2, h3, h4, hexp]
  have hfinal := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoeff (div_nonneg (siftDensity_pos (b := b) h2M).le hMt_pos.le)) hX_pos.le
  have herr_mul := mul_le_mul_of_nonneg_left hbv_double (by linarith only [hlog10] : 0 ≤ Real.log X)
  linarith only [hsum_le, hmain_comb, herr_mul, herr_V, hfinal]

/-! ### 5. Step 2d: Medium Primes $X^{1/2 - 2\eta} < d \le X^\alpha$ via Two-Regime Selberg + Riemann Sum -/

private lemma medium_primes_log_sum_upper {M u₀ : ℕ} (hM : 1 ≤ M) (h2M : 2 ∣ M)
    {η α ε_S : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 16) (hα_low : 1 / 2 < α) (hα_high : α < 1)
    (hε_S : 0 < ε_S) {N : ℕ} (hN : 1 ≤ N) :
    ∀ᶠ X : ℝ in atTop,
      let b := ⌊(Real.log X) ^ 2⌋₊
      let h := (α - (1 / 2 - 2 * η)) / (N : ℝ)
      (∑ d ∈ (Finset.Icc 1 ⌊X ^ α⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ X ^ ((1 : ℝ) / 2 - 2 * η) < (d : ℝ)),
        Real.log (d : ℝ) *
          (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
              q.Prime ∧ q % M = u₀ % M ∧ d ∣ q - 1 ∧ (q - 1).Coprime (siftProd M b)).card : ℝ)) ≤
        (2 + 2 * ε_S) * (1 + h / (1 - α)) *
          Real.log ((1 / 2 + 2 * η) / (1 - α)) * (siftDensity M b / (M.totient : ℝ)) * X := by
  obtain ⟨C_M, hC_M, hMert⟩ := mertens_first_interval_upper
  have hMt_pos : (0 : ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr hM
  have h1α : 0 < 1 - α := sub_pos.mpr hα_high
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  set a₀ : ℝ := 1 / 2 - 2 * η
  set h : ℝ := (α - a₀) / (N : ℝ)
  have ha₀_lt : a₀ < α := by dsimp only [a₀]; linarith
  have hh_pos : 0 < h := div_pos (sub_pos.mpr ha₀_lt) hN_pos
  have hlog_ratio_pos : 0 < Real.log ((1 / 2 + 2 * η) / (1 - α)) := by
    apply Real.log_pos; rw [one_lt_div h1α]; linarith
  set δ_m : ℝ := min (ε_S / (16 * (2 + ε_S))) (1 / 4)
  have hδ_m : 0 < δ_m := lt_min (by positivity) (by norm_num)
  have h_aux : ∀ᶠ X : ℝ in atTop,
      (Real.log X) ^ 2 ≤ X ^ a₀ ∧
      2 ≤ X ^ a₀ ∧
      Real.log (M : ℝ) ≤ δ_m * (1 - α) * Real.log X ∧
      1 / (X ^ a₀ - 1) ≤ δ_m ∧
      C_M ≤ δ_m * h * Real.log X ∧
      Real.exp 10 ≤ X := by
    have hlp := (isLittleO_log_rpow_rpow_atTop 2 (by dsimp only [a₀]; linarith : 0 < a₀)).bound zero_lt_one
    have hpow2 := (tendsto_rpow_atTop (by dsimp only [a₀]; linarith : 0 < a₀)).eventually
      (eventually_ge_atTop (max 2 (1 / δ_m + 1)))
    filter_upwards [hlp, hpow2,
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop
        (max 10 (max (Real.log (M : ℝ) / (δ_m * (1 - α)) + 1) (C_M / (δ_m * h) + 1)))),
      eventually_ge_atTop (Real.exp 10)] with X hlpX hp2 hlog_big hexp10
    have hX_pos : 0 < X := (Real.exp_pos 10).trans_le hexp10
    have hlog10 : 10 ≤ Real.log X := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 10) hexp10
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul] at hlpX
    refine ⟨by simpa [Real.rpow_two] using hlpX, (le_max_left _ _).trans hp2, ?_, ?_, ?_, hexp10⟩
    · have h1 := (le_max_left _ _).trans ((le_max_right 10 _).trans hlog_big)
      have := (div_le_iff₀ (mul_pos hδ_m h1α)).mp (by linarith : Real.log (M : ℝ) / (δ_m * (1 - α)) ≤ Real.log X)
      linarith
    · have hXa2 : 2 ≤ X ^ a₀ := (le_max_left _ _).trans hp2
      have h1 := (le_max_right 2 _).trans hp2
      rw [div_le_iff₀ (by linarith)]
      have := (div_le_iff₀ hδ_m).mp (by linarith : 1 / δ_m ≤ X ^ a₀ - 1)
      linarith
    · have h1 := (le_max_right _ _).trans ((le_max_right 10 _).trans hlog_big)
      have := (div_le_iff₀ (mul_pos hδ_m hh_pos)).mp (by linarith : C_M / (δ_m * h) ≤ Real.log X)
      linarith
  filter_upwards [goldfeld_selberg_upper (u₀ := u₀) hM h2M hε_S hα_high, h_aux] with X hsel haux
  rcases haux with ⟨hb_pow, hXa2, hlogM, hinv_X, hCM_le, hexp10⟩
  intro b
  have hX_pos : 0 < X := (Real.exp_pos 10).trans_le hexp10
  have hX1 : 1 < X := lt_of_lt_of_le (by linarith [Real.exp_one_gt_two, Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 10)]) hexp10
  have hlog10 : 10 ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 10) hexp10
  have hb_le : (b : ℝ) ≤ (Real.log X) ^ 2 := Nat.floor_le (by positivity)
  set S_med := (Finset.Icc 1 ⌊X ^ α⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ X ^ a₀ < (d : ℝ))
  let θ : ℕ → ℝ := fun j ↦ a₀ + (j : ℝ) * h
  let slice : ℕ → Finset ℕ := fun j ↦
    (Finset.Icc 1 ⌊X ^ (θ (j + 1))⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ X ^ (θ j) < (d : ℝ))
  -- Cover S_med by the N slices:
  have hcover : S_med ⊆ (Finset.range N).biUnion slice := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdI, hdP, hda₀⟩
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hdP.pos
    have hd_le_α : (d : ℝ) ≤ X ^ α :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hdI).2).trans (Nat.floor_le (by positivity))
    have hlogd_gt : a₀ * Real.log X < Real.log (d : ℝ) := by
      have := Real.log_lt_log (by positivity) hda₀; rwa [Real.log_rpow hX_pos] at this
    have hlogd_le : Real.log (d : ℝ) ≤ α * Real.log X := by
      have := Real.log_le_log hd_pos hd_le_α; rwa [Real.log_rpow hX_pos] at this
    set r : ℝ := (Real.log (d : ℝ) / Real.log X - a₀) / h
    have hr_pos : 0 < r := div_pos (by rw [sub_pos, lt_div_iff₀ (by linarith)]; exact hlogd_gt) hh_pos
    have hr_le_N : r ≤ (N : ℝ) := by
      dsimp only [r, h]
      rw [div_le_iff₀ (by positivity)]
      have : Real.log (d : ℝ) / Real.log X ≤ α := (div_le_iff₀ (by linarith)).mpr hlogd_le
      have hNh : (N : ℝ) * ((α - a₀) / (N : ℝ)) = α - a₀ := mul_div_cancel₀ _ hN_pos.ne'
      linarith
    set j : ℕ := if (⌊r⌋₊ : ℝ) = r then ⌊r⌋₊ - 1 else ⌊r⌋₊
    have hj_lt_N : j < N := by
      dsimp only [j]
      split_ifs with heq
      · have hfl_pos : 1 ≤ ⌊r⌋₊ := by
          by_contra! h0; have : ⌊r⌋₊ = 0 := by omega
          rw [this, Nat.cast_zero] at heq; linarith
        have hfl_le : ⌊r⌋₊ ≤ N := Nat.floor_le_of_le hr_le_N
        omega
      · have hlt : (⌊r⌋₊ : ℝ) < (N : ℝ) :=
          lt_of_lt_of_le (lt_of_le_of_ne (Nat.floor_le hr_pos.le) heq) hr_le_N
        exact_mod_cast hlt
    have hj_lo : (j : ℝ) < r := by
      dsimp only [j]
      split_ifs with heq
      · have hfl_pos : 1 ≤ ⌊r⌋₊ := by
          by_contra! h0; have : ⌊r⌋₊ = 0 := by omega
          rw [this, Nat.cast_zero] at heq; linarith
        have : ((⌊r⌋₊ - 1 : ℕ) : ℝ) = (⌊r⌋₊ : ℝ) - 1 := by rw [Nat.cast_sub hfl_pos, Nat.cast_one]
        linarith
      · exact lt_of_le_of_ne (Nat.floor_le hr_pos.le) heq
    have hj_hi : r ≤ ((j + 1 : ℕ) : ℝ) := by
      dsimp only [j]
      split_ifs with heq
      · have hfl_pos : 1 ≤ ⌊r⌋₊ := by
          by_contra! h0; have : ⌊r⌋₊ = 0 := by omega
          rw [this, Nat.cast_zero] at heq; linarith
        have : ⌊r⌋₊ - 1 + 1 = ⌊r⌋₊ := Nat.sub_add_cancel hfl_pos
        rw [this]; exact heq.ge
      · push_cast; exact (Nat.lt_floor_add_one r).le
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt_N,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdP.one_le, Nat.le_floor ?_⟩, hdP, ?_⟩⟩
    · rw [← Real.log_le_log_iff hd_pos (by positivity), Real.log_rpow hX_pos]
      have h1 : Real.log (d : ℝ) / Real.log X - a₀ ≤ ((j + 1 : ℕ) : ℝ) * h :=
        (div_le_iff₀ hh_pos).mp hj_hi
      have h2 := mul_le_mul_of_nonneg_right (show Real.log (d : ℝ) / Real.log X ≤ θ (j + 1) by
        dsimp only [θ]; linarith) (by linarith : 0 ≤ Real.log X)
      rwa [div_mul_cancel₀ _ (by linarith : Real.log X ≠ 0)] at h2
    · rw [← Real.log_lt_log_iff (by positivity) hd_pos, Real.log_rpow hX_pos]
      have h1 : (j : ℝ) * h < Real.log (d : ℝ) / Real.log X - a₀ := (lt_div_iff₀ hh_pos).mp hj_lo
      have h2 := mul_lt_mul_of_pos_right (show θ j < Real.log (d : ℝ) / Real.log X by
        dsimp only [θ]; linarith) (by linarith : 0 < Real.log X)
      rwa [div_mul_cancel₀ _ (by linarith : Real.log X ≠ 0)] at h2
  -- Bound each slice j ∈ range N via goldfeld_selberg_upper + mertens_first_interval_upper:
  have hslice_le : ∀ j ∈ Finset.range N,
      (∑ d ∈ slice j, Real.log (d : ℝ) *
        (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
            q.Prime ∧ q % M = u₀ % M ∧ d ∣ q - 1 ∧ (q - 1).Coprime (siftProd M b)).card : ℝ)) ≤
      (2 + ε_S) / (1 - δ_m) * (1 + δ_m) ^ 2 *
        (siftDensity M b / (M.totient : ℝ)) * X * (h / (1 - θ (j + 1))) := by
    intro j hj
    have hjN : j + 1 ≤ N := Finset.mem_range.mp hj
    have hθj_ge : a₀ ≤ θ j := by dsimp only [θ]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hθj_le : θ (j + 1) ≤ α := by
      dsimp only [θ]
      have hmul : ((j + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hjN) hh_pos.le
      have hNh : (N : ℝ) * h = α - a₀ := mul_div_cancel₀ _ hN_pos.ne'
      linarith
    have h1θ : 0 < 1 - θ (j + 1) := by linarith
    have hterm : ∀ d ∈ slice j,
        Real.log (d : ℝ) *
          (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
              q.Prime ∧ q % M = u₀ % M ∧ d ∣ q - 1 ∧ (q - 1).Coprime (siftProd M b)).card : ℝ) ≤
        ((2 + ε_S) / (1 - δ_m) * (siftDensity M b / (M.totient : ℝ)) *
          (X / ((1 - θ (j + 1)) * Real.log X))) * (Real.log (d : ℝ) / ((d : ℝ) - 1)) := by
      intro d hd
      rcases Finset.mem_filter.mp hd with ⟨hdI, hdP, hd_gt⟩
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hdP.pos
      have hbd : (b : ℝ) < (d : ℝ) :=
        lt_of_le_of_lt (hb_le.trans (hb_pow.trans (Real.rpow_le_rpow_of_exponent_le hX1.le hθj_ge))) hd_gt
      have hd_le_θ : (d : ℝ) ≤ X ^ (θ (j + 1)) :=
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hdI).2).trans (Nat.floor_le (by positivity))
      have hdX : (d : ℝ) ≤ X ^ α := hd_le_θ.trans (Real.rpow_le_rpow_of_exponent_le hX1.le hθj_le)
      have hsel_d := hsel d hdP hbd hdX
      have hlog_denom : (1 - δ_m) * ((1 - θ (j + 1)) * Real.log X) ≤
          Real.log (X / ((M : ℝ) * d)) := by
        have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
        rw [Real.log_div hX_pos.ne' (mul_pos hM_pos hd_pos).ne', Real.log_mul hM_pos.ne' hd_pos.ne']
        have hlogd : Real.log (d : ℝ) ≤ θ (j + 1) * Real.log X := by
          have := Real.log_le_log hd_pos hd_le_θ; rwa [Real.log_rpow hX_pos] at this
        have h1α_le : δ_m * (1 - α) * Real.log X ≤ δ_m * (1 - θ (j + 1)) * Real.log X :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hδ_m.le) (by linarith)
        linarith
      have h1δm : 0 < 1 - δ_m := by have : δ_m ≤ 1 / 4 := min_le_right _ _; linarith
      have hdiv_le : X / Real.log (X / ((M : ℝ) * d)) ≤
          X / ((1 - δ_m) * ((1 - θ (j + 1)) * Real.log X)) :=
        div_le_div_of_nonneg_left hX_pos.le (by positivity) hlog_denom
      have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ d := by exact_mod_cast hdP.two_le
        linarith
      have h1 : (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
            q.Prime ∧ q % M = u₀ % M ∧ d ∣ q - 1 ∧ (q - 1).Coprime (siftProd M b)).card : ℝ) ≤
          (2 + ε_S) * (siftDensity M b / ((M.totient : ℝ) * ((d : ℝ) - 1))) *
            (X / ((1 - δ_m) * ((1 - θ (j + 1)) * Real.log X))) :=
        hsel_d.trans (mul_le_mul_of_nonneg_left hdiv_le (mul_nonneg (by positivity)
          (div_nonneg (siftDensity_pos h2M).le (mul_pos hMt_pos hd1_pos).le)))
      exact (mul_le_mul_of_nonneg_left h1 (Real.log_nonneg (by exact_mod_cast hdP.one_le))).trans_eq
        (by
          have : Real.log X ≠ 0 := by linarith
          field_simp)
    have hXθ_ge : X ^ a₀ ≤ X ^ (θ j) := Real.rpow_le_rpow_of_exponent_le hX1.le hθj_ge
    have hXθ_le : X ^ (θ j) ≤ X ^ (θ (j + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hX1.le (by dsimp only [θ]; push_cast; linarith)
    have hmert_j := hMert (X ^ (θ j)) (X ^ (θ (j + 1))) (hXa2.trans hXθ_ge) hXθ_le
    have hlog_div : Real.log (X ^ (θ (j + 1)) / X ^ (θ j)) = h * Real.log X := by
      rw [← Real.rpow_sub hX_pos, Real.log_rpow hX_pos]
      dsimp only [θ]; push_cast; ring
    rw [hlog_div] at hmert_j
    have hinv_j : 1 / (X ^ (θ j) - 1) ≤ δ_m :=
      (one_div_le_one_div_of_le (by linarith) (by linarith)).trans hinv_X
    have hmert_j' : (∑ d ∈ slice j, Real.log (d : ℝ) / ((d : ℝ) - 1)) ≤
        (1 + δ_m) ^ 2 * (h * Real.log X) := by
      refine hmert_j.trans ?_
      have h1 : 1 + 1 / (X ^ (θ j) - 1) ≤ 1 + δ_m := by linarith
      have h2 : h * Real.log X + C_M ≤ (1 + δ_m) * (h * Real.log X) := by linarith
      exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by ring)
    have h1δm : 0 < 1 - δ_m := by have : δ_m ≤ 1 / 4 := min_le_right _ _; linarith
    calc (∑ d ∈ slice j, Real.log (d : ℝ) *
            (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
                q.Prime ∧ q % M = u₀ % M ∧ d ∣ q - 1 ∧ (q - 1).Coprime (siftProd M b)).card : ℝ))
        ≤ ((2 + ε_S) / (1 - δ_m) * (siftDensity M b / (M.totient : ℝ)) *
            (X / ((1 - θ (j + 1)) * Real.log X))) *
          (∑ d ∈ slice j, Real.log (d : ℝ) / ((d : ℝ) - 1)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ ((2 + ε_S) / (1 - δ_m) * (siftDensity M b / (M.totient : ℝ)) *
            (X / ((1 - θ (j + 1)) * Real.log X))) * ((1 + δ_m) ^ 2 * (h * Real.log X)) :=
          mul_le_mul_of_nonneg_left hmert_j'
            (mul_nonneg (mul_nonneg (div_nonneg (by positivity) h1δm.le)
              (div_nonneg (siftDensity_pos h2M).le hMt_pos.le)) (by positivity))
      _ = (2 + ε_S) / (1 - δ_m) * (1 + δ_m) ^ 2 *
            (siftDensity M b / (M.totient : ℝ)) * X * (h / (1 - θ (j + 1))) := by
          have : Real.log X ≠ 0 := by linarith
          field_simp
  -- Sum over j ∈ range N and apply riemann_upper_sum_le:
  have hsum_cover :
      (∑ d ∈ S_med, Real.log (d : ℝ) *
        (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
            q.Prime ∧ q % M = u₀ % M ∧ d ∣ q - 1 ∧ (q - 1).Coprime (siftProd M b)).card : ℝ)) ≤
      ∑ j ∈ Finset.range N, ∑ d ∈ slice j, Real.log (d : ℝ) *
        (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
            q.Prime ∧ q % M = u₀ % M ∧ d ∣ q - 1 ∧ (q - 1).Coprime (siftProd M b)).card : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hcover fun d hd _ ↦ by
      rcases Finset.mem_biUnion.mp hd with ⟨_, _, hd'⟩
      exact mul_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hd').2.1.one_le))
        (Nat.cast_nonneg _)).trans ?_
    exact sum_biUnion_le_real fun d hd ↦ by
      rcases Finset.mem_biUnion.mp hd with ⟨_, _, hd'⟩
      exact mul_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hd').2.1.one_le))
        (Nat.cast_nonneg _)
  have hriem := riemann_upper_sum_le ha₀_lt hα_high hN
  have h1a₀ : 1 - a₀ = 1 / 2 + 2 * η := by dsimp only [a₀]; ring
  rw [h1a₀] at hriem
  have h1δm : 0 < 1 - δ_m := by have : δ_m ≤ 1 / 4 := min_le_right _ _; linarith
  have hcoeff : (2 + ε_S) / (1 - δ_m) * (1 + δ_m) ^ 2 ≤ 2 + 2 * ε_S := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h1δm]
    have hδ_le1 : δ_m ≤ ε_S / (16 * (2 + ε_S)) := min_le_left _ _
    have hδ_le2 : δ_m ≤ 1 / 4 := min_le_right _ _
    have hδ_mul : δ_m * (2 + ε_S) ≤ ε_S / 16 := by
      have := (le_div_iff₀ (by positivity : 0 < 16 * (2 + ε_S))).mp hδ_le1; linarith
    have h1 : (1 + δ_m) ^ 2 ≤ 1 + 3 * δ_m := by nlinarith
    have h2 : (2 + ε_S) * (1 + δ_m) ^ 2 ≤ (2 + ε_S) + 3 * (δ_m * (2 + ε_S)) := by
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 + ε_S); linarith
    have h3 : (2 + 2 * ε_S) * δ_m ≤ 2 * (δ_m * (2 + ε_S)) := by nlinarith
    linarith
  calc (∑ d ∈ S_med, Real.log (d : ℝ) *
          (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
              q.Prime ∧ q % M = u₀ % M ∧ d ∣ q - 1 ∧ (q - 1).Coprime (siftProd M b)).card : ℝ))
      ≤ ∑ j ∈ Finset.range N, (2 + ε_S) / (1 - δ_m) * (1 + δ_m) ^ 2 *
          (siftDensity M b / (M.totient : ℝ)) * X * (h / (1 - θ (j + 1))) :=
        hsum_cover.trans (Finset.sum_le_sum hslice_le)
    _ = ((2 + ε_S) / (1 - δ_m) * (1 + δ_m) ^ 2 * (siftDensity M b / (M.totient : ℝ)) * X) *
          ∑ j ∈ Finset.range N, h / (1 - θ (j + 1)) := by rw [← Finset.mul_sum]
    _ ≤ ((2 + ε_S) / (1 - δ_m) * (1 + δ_m) ^ 2 * (siftDensity M b / (M.totient : ℝ)) * X) *
          ((1 + h / (1 - α)) * Real.log ((1 / 2 + 2 * η) / (1 - α))) :=
        mul_le_mul_of_nonneg_left hriem
          (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by positivity) h1δm.le) (sq_nonneg _))
            (div_nonneg (siftDensity_pos h2M).le hMt_pos.le)) hX_pos.le)
    _ = ((2 + ε_S) / (1 - δ_m) * (1 + δ_m) ^ 2) *
          ((1 + h / (1 - α)) * Real.log ((1 / 2 + 2 * η) / (1 - α)) *
            (siftDensity M b / (M.totient : ℝ)) * X) := by ring
    _ ≤ (2 + 2 * ε_S) * ((1 + h / (1 - α)) * Real.log ((1 / 2 + 2 * η) / (1 - α)) *
            (siftDensity M b / (M.totient : ℝ)) * X) :=
        mul_le_mul_of_nonneg_right hcoeff
          (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hlog_ratio_pos.le)
            (div_nonneg (siftDensity_pos h2M).le hMt_pos.le)) hX_pos.le)
    _ = _ := by ring

/-! ### 6. Steps 2a–2b: Decomposition of $\log(q - 1)$ and Prime-Power Tails -/

private lemma sum_Icc_inv_pow_ge_two_le {p K : ℕ} (hp : 2 ≤ p) :
    (∑ k ∈ Finset.Icc 2 K, ((p : ℝ) ^ k)⁻¹) ≤ 2 / ((p : ℝ) ^ 2) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hgeom : ∀ m : ℕ, 1 ≤ m →
      ((p : ℝ) - 1) / (p : ℝ) * (∑ k ∈ Finset.Icc 2 (m + 1), ((p : ℝ) ^ k)⁻¹) =
        ((p : ℝ) ^ 2)⁻¹ - ((p : ℝ) ^ (m + 2))⁻¹ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton]
      have : (p : ℝ) ≠ 0 := hp_pos.ne'
      field_simp
    | succ r hr ihr =>
      rw [show r + 1 + 1 = (r + 1) + 1 from rfl,
        Finset.sum_Icc_succ_top (by omega : 2 ≤ r + 1 + 1), mul_add, ihr,
        show r + 1 + 1 = r + 2 by omega]
      have : (p : ℝ) ≠ 0 := hp_pos.ne'
      have hpr : (p : ℝ) ^ (r + 2) ≠ 0 := pow_ne_zero _ this
      have hpow : (p : ℝ) ^ (r + 1 + 2) = (p : ℝ) ^ (r + 2) * (p : ℝ) := by
        rw [show r + 1 + 2 = (r + 2) + 1 by omega, pow_succ]
      rw [hpow]; field_simp; ring
  have htele : (∑ k ∈ Finset.Icc 2 K, ((p : ℝ) ^ k)⁻¹) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
    by_cases hK2 : 2 ≤ K
    · have hg := hgeom (K - 1) (by omega)
      rw [show K - 1 + 1 = K by omega] at hg
      have hle : ((p : ℝ) ^ 2)⁻¹ - ((p : ℝ) ^ (K - 1 + 2))⁻¹ ≤ ((p : ℝ) ^ 2)⁻¹ := by
        have : (0 : ℝ) ≤ ((p : ℝ) ^ (K - 1 + 2))⁻¹ := by positivity
        linarith
      have hdiv := mul_le_mul_of_nonneg_left (hg ▸ hle) (div_nonneg hp_pos.le hp1.le)
      have hcancel : (p : ℝ) / ((p : ℝ) - 1) * (((p : ℝ) - 1) / (p : ℝ)) = 1 := by field_simp
      rw [← mul_assoc, hcancel, one_mul] at hdiv
      refine hdiv.trans_eq ?_
      field_simp
    · have : Finset.Icc 2 K = ∅ := Finset.Icc_eq_empty (by omega)
      rw [this, Finset.sum_empty]; positivity
  refine htele.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma sum_Icc_inv_sq_tail_le {b N : ℕ} (hb : 2 ≤ b) :
    (∑ m ∈ Finset.Icc (b + 1) N, (1 : ℝ) / ((m : ℝ) ^ 2)) ≤ 1 / (b : ℝ) := by
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  by_cases hN : b + 1 ≤ N
  · have hterm : ∀ m ∈ Finset.Icc (b + 1) N,
        (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 1 / (((m - 1 : ℕ) : ℝ)) - 1 / (m : ℝ) := by
      intro m hm
      have hm2 : 2 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
      have hc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega)
      rw [hc]
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ m := by exact_mod_cast hm2
        linarith
      have heq : 1 / ((m : ℝ) - 1) - 1 / (m : ℝ) = 1 / ((m : ℝ) * ((m : ℝ) - 1)) := by
        field_simp; ring
      rw [heq]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    refine (Finset.sum_le_sum hterm).trans ?_
    have htele : ∀ k : ℕ, (∑ m ∈ Finset.Icc (b + 1) (b + 1 + k),
        (1 / (((m - 1 : ℕ) : ℝ)) - 1 / (m : ℝ))) = 1 / (b : ℝ) - 1 / (((b + 1 + k : ℕ) : ℝ)) := by
      intro k
      induction k with
      | zero => simp
      | succ r ih =>
        rw [show b + 1 + (r + 1) = (b + 1 + r) + 1 by omega,
          Finset.sum_Icc_succ_top (by omega : b + 1 ≤ (b + 1 + r) + 1), ih]
        simp only [Nat.add_sub_cancel]; ring
    have heqN : N = b + 1 + (N - (b + 1)) := by omega
    rw [heqN, htele (N - (b + 1))]
    have : (0 : ℝ) ≤ 1 / (((b + 1 + (N - (b + 1)) : ℕ) : ℝ)) := by positivity
    linarith
  · have : Finset.Icc (b + 1) N = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; positivity

private lemma prime_powers_log_decomp {M u₀ b : ℕ} {α η X : ℝ} (hM : 1 ≤ M)
    (hM_cap : ∀ q : ℕ, q % M = u₀ % M → ∀ p k : ℕ, p.Prime → p ∣ M → p ^ k ∣ q - 1 → p ^ k ≤ M)
    (hb : 2 ≤ b) (hX : 2 ≤ X) :
    let W := siftProd M b
    let Q := (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ q.Prime ∧ q % M = u₀ % M ∧ (q - 1).Coprime W
    (∑ q ∈ Q, Real.log ((q - 1 : ℕ) : ℝ)) ≤
      (M : ℝ) * Real.log (M : ℝ) * (Q.card : ℝ) +
      2 * X * Real.log X / (b : ℝ) +
      (∑ d ∈ (Finset.Icc 1 ⌊X ^ ((1 : ℝ) / 2 - 2 * η)⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ b < d),
        Real.log (d : ℝ) * ((Q.filter fun q ↦ d ∣ q - 1).card : ℝ)) +
      (∑ d ∈ (Finset.Icc 1 ⌊X ^ α⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ X ^ ((1 : ℝ) / 2 - 2 * η) < (d : ℝ)),
        Real.log (d : ℝ) * ((Q.filter fun q ↦ d ∣ q - 1).card : ℝ)) +
      ((Q.filter fun q ↦ ∃ P : ℕ, P.Prime ∧ P ∣ q - 1 ∧ X ^ α < (P : ℝ)).card : ℝ) * Real.log X := by
  intro W Q
  have hX_pos : 0 < X := by linarith
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  -- For each q ∈ Q, log (q - 1) = ∑_{p ∈ (q-1).primeFactors} (q-1).factorization p * log p.
  have hlog_q : ∀ q ∈ Q,
      Real.log ((q - 1 : ℕ) : ℝ) ≤
        (M : ℝ) * Real.log (M : ℝ) +
        (∑ p ∈ (q - 1).primeFactors.filter (b < ·),
          (((q - 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
        (∑ p ∈ (q - 1).primeFactors.filter (fun p : ℕ ↦ b < p ∧ (p : ℝ) ≤ X ^ ((1 : ℝ) / 2 - 2 * η)),
          Real.log (p : ℝ)) +
        (∑ p ∈ (q - 1).primeFactors.filter (fun p : ℕ ↦ X ^ ((1 : ℝ) / 2 - 2 * η) < (p : ℝ) ∧ (p : ℝ) ≤ X ^ α),
          Real.log (p : ℝ)) +
        (if ∃ P : ℕ, P.Prime ∧ P ∣ q - 1 ∧ X ^ α < (P : ℝ) then Real.log X else 0) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hqI, hqP, hqM, hqW⟩
    have hn_pos : 0 < q - 1 := by have := hqP.two_le; omega
    have hprod : ((q - 1 : ℕ) : ℝ) =
        ∏ p ∈ (q - 1).primeFactors, ((p : ℝ) ^ ((q - 1).factorization p)) := by
      have hnat : q - 1 = ∏ p ∈ (q - 1).primeFactors, p ^ ((q - 1).factorization p) := by
        simpa [Finsupp.prod] using (Nat.prod_factorization_pow_eq_self hn_pos.ne').symm
      exact_mod_cast hnat
    have hlog_eq : Real.log ((q - 1 : ℕ) : ℝ) =
        ∑ p ∈ (q - 1).primeFactors, (((q - 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ) := by
      rw [hprod, Real.log_prod fun p hp ↦
        pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
      exact Finset.sum_congr rfl fun p _ ↦ Real.log_pow _ _
    -- Every prime factor of q - 1 either divides M or is > b.
    have hpf_part : (q - 1).primeFactors =
        (q - 1).primeFactors.filter (· ∣ M) ∪ (q - 1).primeFactors.filter (b < ·) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        by_cases hpM : p ∣ M
        · exact Or.inl ⟨hp, hpM⟩
        · right; refine ⟨hp, ?_⟩
          by_contra! hpb
          have hpW : p ∣ W := Nat.dvd_of_mem_primeFactors
            (mem_primeFactors_siftProd.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpb, hpM⟩)
          exact (Nat.prime_of_mem_primeFactors hp).ne_one
            (Nat.eq_one_of_dvd_coprimes hqW (Nat.dvd_of_mem_primeFactors hp) hpW)
      · exact fun h ↦ h.elim And.left And.left
    have hpart_le : (∑ p ∈ (q - 1).primeFactors,
          (((q - 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
        (∑ p ∈ (q - 1).primeFactors.filter (· ∣ M),
          (((q - 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ)) +
        (∑ p ∈ (q - 1).primeFactors.filter (b < ·),
          (((q - 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ)) := by
      conv_lhs => rw [hpf_part]
      exact sum_union_le_real fun p hp ↦ by
        have hpf : p ∈ (q - 1).primeFactors := hpf_part ▸ hp
        exact mul_nonneg (Nat.cast_nonneg _)
          (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hpf).one_le))
    have hM_part : (∑ p ∈ (q - 1).primeFactors.filter (· ∣ M),
          (((q - 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
        (M : ℝ) * Real.log (M : ℝ) := by
      have hterm : ∀ p ∈ (q - 1).primeFactors.filter (· ∣ M),
          (((q - 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ) ≤ Real.log (M : ℝ) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpf, hpM⟩
        have hpP := Nat.prime_of_mem_primeFactors hpf
        have hleM : p ^ (q - 1).factorization p ≤ M :=
          hM_cap q hqM p _ hpP hpM (Nat.ordProj_dvd (q - 1) p)
        have hleM_R : ((p : ℝ) ^ (q - 1).factorization p) ≤ (M : ℝ) := by exact_mod_cast hleM
        have hpos : (0 : ℝ) < (p : ℝ) ^ (q - 1).factorization p :=
          pow_pos (Nat.cast_pos.mpr hpP.pos) _
        have hlog := Real.log_le_log hpos hleM_R
        rwa [Real.log_pow] at hlog
      have hcard_le : ((q - 1).primeFactors.filter (· ∣ M)).card ≤ M := by
        have hsub : (q - 1).primeFactors.filter (· ∣ M) ⊆ Finset.Icc 1 M := fun p hp ↦ by
          rcases Finset.mem_filter.mp hp with ⟨hpf, hpM⟩
          exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpf).one_le, Nat.le_of_dvd hM hpM⟩
        exact (Finset.card_le_card hsub).trans_eq (by simp [Nat.card_Icc])
      have hM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
      calc (∑ p ∈ (q - 1).primeFactors.filter (· ∣ M),
              (((q - 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ))
          ≤ ∑ _p ∈ (q - 1).primeFactors.filter (· ∣ M), Real.log (M : ℝ) := Finset.sum_le_sum hterm
        _ = (((q - 1).primeFactors.filter (· ∣ M)).card : ℝ) * Real.log (M : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M : ℝ) * Real.log (M : ℝ) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) hM_nn
    -- Split (q-1).factorization p = ((q-1).factorization p - 1) + 1 on p > b:
    have hb_split : (∑ p ∈ (q - 1).primeFactors.filter (b < ·),
          (((q - 1).factorization p : ℕ) : ℝ) * Real.log (p : ℝ)) =
        (∑ p ∈ (q - 1).primeFactors.filter (b < ·),
          (((q - 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) +
        (∑ p ∈ (q - 1).primeFactors.filter (b < ·), Real.log (p : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have h1 : 1 ≤ (q - 1).factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization (q - 1) ▸ (Finset.mem_filter.mp hp).1))
      have hcast : (((q - 1).factorization p - 1 : ℕ) : ℝ) + 1 = (((q - 1).factorization p : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel h1
      rw [← hcast]; ring
    -- Split ∑_{p > b} log p into small, medium, and > X^α:
    set S1 := (q - 1).primeFactors.filter (fun p : ℕ ↦ b < p ∧ (p : ℝ) ≤ X ^ ((1 : ℝ) / 2 - 2 * η))
    set S2 := (q - 1).primeFactors.filter (fun p : ℕ ↦ X ^ ((1 : ℝ) / 2 - 2 * η) < (p : ℝ) ∧ (p : ℝ) ≤ X ^ α)
    set S3 := (q - 1).primeFactors.filter (fun p : ℕ ↦ X ^ α < (p : ℝ))
    have hcov3 : (q - 1).primeFactors.filter (b < ·) ⊆ (S1 ∪ S2) ∪ S3 := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpf, hbp⟩
      by_cases h1 : (p : ℝ) ≤ X ^ ((1 : ℝ) / 2 - 2 * η)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpf, hbp, h1⟩))
      · push Not at h1
        by_cases h2 : (p : ℝ) ≤ X ^ α
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpf, h1, h2⟩))
        · push Not at h2
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpf, h2⟩)
    have hS3_le : (∑ p ∈ S3, Real.log (p : ℝ)) ≤
        if ∃ P : ℕ, P.Prime ∧ P ∣ q - 1 ∧ X ^ α < (P : ℝ) then Real.log X else 0 := by
      split_ifs with hex
      · have hle_log : (∑ p ∈ S3, Real.log (p : ℝ)) ≤ Real.log ((q - 1 : ℕ) : ℝ) := by
          rw [hlog_eq]
          refine (Finset.sum_le_sum fun p hp ↦ ?_).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ ↦
              mul_nonneg (Nat.cast_nonneg _)
                (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)))
          have h1 : (1 : ℝ) ≤ (((q - 1).factorization p : ℕ) : ℝ) := by
            exact_mod_cast Nat.pos_of_ne_zero
              (Finsupp.mem_support_iff.mp (Nat.support_factorization (q - 1) ▸ (Finset.mem_filter.mp hp).1))
          exact le_mul_of_one_le_left
            (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le)) h1
        have hqX : ((q - 1 : ℕ) : ℝ) ≤ X :=
          (Nat.cast_le.mpr ((Nat.sub_le q 1).trans (Finset.mem_Icc.mp hqI).2)).trans (Nat.floor_le hX_pos.le)
        exact hle_log.trans (Real.log_le_log (Nat.cast_pos.mpr hn_pos) hqX)
      · have hS3_emp : S3 = ∅ := by
          ext p; simp only [S3, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hpf hgt
          exact hex ⟨p, Nat.prime_of_mem_primeFactors hpf, Nat.dvd_of_mem_primeFactors hpf, hgt⟩
        rw [hS3_emp, Finset.sum_empty]
    have hsum3 : (∑ p ∈ (q - 1).primeFactors.filter (b < ·), Real.log (p : ℝ)) ≤
        (∑ p ∈ S1, Real.log (p : ℝ)) + (∑ p ∈ S2, Real.log (p : ℝ)) + (∑ p ∈ S3, Real.log (p : ℝ)) := by
      have hnn : ∀ p ∈ (S1 ∪ S2) ∪ S3, 0 ≤ Real.log (p : ℝ) := fun p hp ↦ by
        have hpf : p ∈ (q - 1).primeFactors := by
          rcases Finset.mem_union.mp hp with h12 | h3
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · exact (Finset.mem_filter.mp h1).1
            · exact (Finset.mem_filter.mp h2).1
          · exact (Finset.mem_filter.mp h3).1
        exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hpf).one_le)
      refine (Finset.sum_le_sum_of_subset_of_nonneg hcov3 fun p hp _ ↦ hnn p hp).trans ?_
      exact (sum_union_le_real hnn).trans
        (add_le_add (sum_union_le_real fun p hp ↦ hnn p (Finset.mem_union_left _ hp)) le_rfl)
    linarith [hlog_eq, hpart_le, hM_part, hb_split, hsum3, hS3_le]
  -- Sum hlog_q over q ∈ Q and swap the three inner sums!
  have hsum_all := Finset.sum_le_sum hlog_q
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_all
  -- Bound the higher prime-power sum:
  have hpow2_le :
      (∑ q ∈ Q, ∑ p ∈ (q - 1).primeFactors.filter (b < ·),
        (((q - 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
      2 * X * Real.log X / (b : ℝ) := by
    set K := Nat.log 2 ⌊X⌋₊
    have hq_term : ∀ q ∈ Q,
        (∑ p ∈ (q - 1).primeFactors.filter (b < ·),
          (((q - 1).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) ≤
        Real.log X * ∑ p ∈ (Finset.Icc (b + 1) ⌊X⌋₊).filter Nat.Prime,
          ∑ k ∈ Finset.Icc 2 K, if p ^ k ∣ q - 1 then (1 : ℝ) else 0 := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqI, hqP, _, _⟩
      have hn_pos : 0 < q - 1 := by have := hqP.two_le; omega
      have hq_le : q - 1 ≤ ⌊X⌋₊ := (Nat.sub_le q 1).trans (Finset.mem_Icc.mp hqI).2
      rw [Finset.mul_sum]
      have hsub : (q - 1).primeFactors.filter (b < ·) ⊆ (Finset.Icc (b + 1) ⌊X⌋₊).filter Nat.Prime := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpf, hbp⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,
          (Nat.le_of_dvd hn_pos (Nat.dvd_of_mem_primeFactors hpf)).trans hq_le⟩,
          Nat.prime_of_mem_primeFactors hpf⟩
      refine (Finset.sum_le_sum fun p hp ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
          mul_nonneg hlogX_nn (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num))
      rcases Finset.mem_filter.mp hp with ⟨hpf, _⟩
      have hpP := Nat.prime_of_mem_primeFactors hpf
      have hfac_le_K : (q - 1).factorization p ≤ K := by
        have h1 : 2 ^ (q - 1).factorization p ≤ ⌊X⌋₊ :=
          (Nat.pow_le_pow_left hpP.two_le _).trans
            ((Nat.le_of_dvd hn_pos (Nat.ordProj_dvd (q - 1) p)).trans hq_le)
        exact Nat.le_log_of_pow_le one_lt_two h1
      have hcount_eq : (∑ k ∈ Finset.Icc 2 K, if p ^ k ∣ q - 1 then (1 : ℝ) else 0) =
          (((q - 1).factorization p - 1 : ℕ) : ℝ) := by
        rw [Finset.sum_boole]
        have hflt : (Finset.Icc 2 K).filter (fun k : ℕ ↦ p ^ k ∣ q - 1) =
            Finset.Icc 2 ((q - 1).factorization p) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_Icc,
            hpP.pow_dvd_iff_le_factorization hn_pos.ne']
          omega
        rw [hflt, Nat.card_Icc]
        have hpos1 : 1 ≤ (q - 1).factorization p :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization (q - 1) ▸ hpf))
        have hsub_eq : (q - 1).factorization p + 1 - 2 = (q - 1).factorization p - 1 := by omega
        rw [hsub_eq]
      rw [hcount_eq, mul_comm (Real.log X)]
      have hp_le_X : (p : ℝ) ≤ X :=
        (Nat.cast_le.mpr ((Nat.le_of_dvd hn_pos (Nat.dvd_of_mem_primeFactors hpf)).trans hq_le)).trans
          (Nat.floor_le hX_pos.le)
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hpP.pos) hp_le_X)
        (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum hq_term).trans ?_
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner_p : ∀ p ∈ (Finset.Icc (b + 1) ⌊X⌋₊).filter Nat.Prime,
        (∑ q ∈ Q, ∑ k ∈ Finset.Icc 2 K, if p ^ k ∣ q - 1 then (1 : ℝ) else 0) ≤
          2 * X / ((p : ℝ) ^ 2) := by
      intro p hp
      have hpP := (Finset.mem_filter.mp hp).2
      rw [Finset.sum_comm]
      have hinner_k : ∀ k ∈ Finset.Icc 2 K,
          (∑ q ∈ Q, if p ^ k ∣ q - 1 then (1 : ℝ) else 0) ≤ X * ((p : ℝ) ^ k)⁻¹ := by
        intro k _
        rw [Finset.sum_boole]
        have hpk_pos : 0 < p ^ k := pow_pos hpP.pos k
        have hcard : (Q.filter fun q : ℕ ↦ p ^ k ∣ q - 1).card ≤ ⌊X⌋₊ / (p ^ k) := by
          have hcard_Icc : (Finset.Icc 1 (⌊X⌋₊ / (p ^ k))).card = ⌊X⌋₊ / (p ^ k) := by
            simp [Nat.card_Icc]
          rw [← hcard_Icc]
          refine Finset.card_le_card_of_injOn (fun q : ℕ ↦ (q - 1) / (p ^ k)) (fun q hq ↦ ?_)
            (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_)
          · rcases Finset.mem_filter.mp hq with ⟨hqQ, hdvd⟩
            have hqP := (Finset.mem_filter.mp hqQ).2.1
            have hqle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hqQ).1).2
            have hn_pos : 0 < q - 1 := by have := hqP.two_le; omega
            exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn_pos hdvd) hpk_pos,
              Nat.div_le_div_right ((Nat.sub_le q 1).trans hqle)⟩
          · rcases Finset.mem_filter.mp hq₁ with ⟨hqQ₁, hdvd₁⟩
            rcases Finset.mem_filter.mp hq₂ with ⟨hqQ₂, hdvd₂⟩
            have h1 := Nat.mul_div_cancel' hdvd₁
            have h2 := Nat.mul_div_cancel' hdvd₂
            have hq1_ge := (Finset.mem_filter.mp hqQ₁).2.1.one_le
            have hq2_ge := (Finset.mem_filter.mp hqQ₂).2.1.one_le
            dsimp only at heq
            have hsub : q₁ - 1 = q₂ - 1 := by rw [← h1, ← h2, heq]
            omega
        calc ((Q.filter fun q : ℕ ↦ p ^ k ∣ q - 1).card : ℝ)
            ≤ ((⌊X⌋₊ / (p ^ k) : ℕ) : ℝ) := Nat.cast_le.mpr hcard
          _ ≤ (⌊X⌋₊ : ℝ) / ((p ^ k : ℕ) : ℝ) := Nat.cast_div_le
          _ ≤ X / ((p : ℝ) ^ k) := by
              push_cast; exact div_le_div_of_nonneg_right (Nat.floor_le hX_pos.le) (by positivity)
          _ = X * ((p : ℝ) ^ k)⁻¹ := div_eq_mul_inv _ _
      calc (∑ k ∈ Finset.Icc 2 K, ∑ q ∈ Q, if p ^ k ∣ q - 1 then (1 : ℝ) else 0)
          ≤ ∑ k ∈ Finset.Icc 2 K, X * ((p : ℝ) ^ k)⁻¹ := Finset.sum_le_sum hinner_k
        _ = X * ∑ k ∈ Finset.Icc 2 K, ((p : ℝ) ^ k)⁻¹ := by rw [← Finset.mul_sum]
        _ ≤ X * (2 / ((p : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left (sum_Icc_inv_pow_ge_two_le hpP.two_le) hX_pos.le
        _ = 2 * X / ((p : ℝ) ^ 2) := by ring
    calc Real.log X * (∑ p ∈ (Finset.Icc (b + 1) ⌊X⌋₊).filter Nat.Prime,
            ∑ q ∈ Q, ∑ k ∈ Finset.Icc 2 K, if p ^ k ∣ q - 1 then (1 : ℝ) else 0)
        ≤ Real.log X * ∑ p ∈ (Finset.Icc (b + 1) ⌊X⌋₊).filter Nat.Prime, (2 * X / ((p : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner_p) hlogX_nn
      _ ≤ Real.log X * ∑ m ∈ Finset.Icc (b + 1) ⌊X⌋₊, (2 * X / ((m : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ by positivity) hlogX_nn
      _ = Real.log X * (2 * X * ∑ m ∈ Finset.Icc (b + 1) ⌊X⌋₊, (1 : ℝ) / ((m : ℝ) ^ 2)) := by
          congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ Real.log X * (2 * X * (1 / (b : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_tail_le hb) (by positivity)) hlogX_nn
      _ = 2 * X * Real.log X / (b : ℝ) := by ring
  -- Swap the two prime-divisor sums (small and medium) and the large-prime indicator sum:
  have hswap1 :
      (∑ q ∈ Q, ∑ p ∈ (q - 1).primeFactors.filter (fun p : ℕ ↦ b < p ∧ (p : ℝ) ≤ X ^ ((1 : ℝ) / 2 - 2 * η)),
        Real.log (p : ℝ)) =
      ∑ d ∈ (Finset.Icc 1 ⌊X ^ ((1 : ℝ) / 2 - 2 * η)⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ b < d),
        Real.log (d : ℝ) * ((Q.filter fun q ↦ d ∣ q - 1).card : ℝ) := by
    have hinner : ∀ q ∈ Q,
        (∑ p ∈ (q - 1).primeFactors.filter (fun p : ℕ ↦ b < p ∧ (p : ℝ) ≤ X ^ ((1 : ℝ) / 2 - 2 * η)),
          Real.log (p : ℝ)) =
        ∑ d ∈ (Finset.Icc 1 ⌊X ^ ((1 : ℝ) / 2 - 2 * η)⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ b < d),
          if d ∣ q - 1 then Real.log (d : ℝ) else 0 := by
      intro q hq
      have hn0 : q - 1 ≠ 0 := by have := (Finset.mem_filter.mp hq).2.1.two_le; omega
      rw [← Finset.sum_filter]
      congr 1; ext d
      simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hdP, hdvd, _⟩, hbd, hdle⟩
        exact ⟨⟨⟨hdP.one_le, Nat.le_floor hdle⟩, hdP, hbd⟩, hdvd⟩
      · rintro ⟨⟨⟨_, hdle⟩, hdP, hbd⟩, hdvd⟩
        exact ⟨⟨hdP, hdvd, hn0⟩, hbd, (Nat.cast_le.mpr hdle).trans (Nat.floor_le (by positivity))⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hswap2 :
      (∑ q ∈ Q, ∑ p ∈ (q - 1).primeFactors.filter (fun p : ℕ ↦ X ^ ((1 : ℝ) / 2 - 2 * η) < (p : ℝ) ∧ (p : ℝ) ≤ X ^ α),
        Real.log (p : ℝ)) =
      ∑ d ∈ (Finset.Icc 1 ⌊X ^ α⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ X ^ ((1 : ℝ) / 2 - 2 * η) < (d : ℝ)),
        Real.log (d : ℝ) * ((Q.filter fun q ↦ d ∣ q - 1).card : ℝ) := by
    have hinner : ∀ q ∈ Q,
        (∑ p ∈ (q - 1).primeFactors.filter (fun p : ℕ ↦ X ^ ((1 : ℝ) / 2 - 2 * η) < (p : ℝ) ∧ (p : ℝ) ≤ X ^ α),
          Real.log (p : ℝ)) =
        ∑ d ∈ (Finset.Icc 1 ⌊X ^ α⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ X ^ ((1 : ℝ) / 2 - 2 * η) < (d : ℝ)),
          if d ∣ q - 1 then Real.log (d : ℝ) else 0 := by
      intro q hq
      have hn0 : q - 1 ≠ 0 := by have := (Finset.mem_filter.mp hq).2.1.two_le; omega
      rw [← Finset.sum_filter]
      congr 1; ext d
      simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hdP, hdvd, _⟩, hgt, hdle⟩
        exact ⟨⟨⟨hdP.one_le, Nat.le_floor hdle⟩, hdP, hgt⟩, hdvd⟩
      · rintro ⟨⟨⟨_, hdle⟩, hdP, hgt⟩, hdvd⟩
        exact ⟨⟨hdP, hdvd, hn0⟩, hgt, (Nat.cast_le.mpr hdle).trans (Nat.floor_le (by positivity))⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hind_eq :
      (∑ q ∈ Q, if ∃ P : ℕ, P.Prime ∧ P ∣ q - 1 ∧ X ^ α < (P : ℝ) then Real.log X else 0) =
      ((Q.filter fun q ↦ ∃ P : ℕ, P.Prime ∧ P ∣ q - 1 ∧ X ^ α < (P : ℝ)).card : ℝ) * Real.log X := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  linarith [hsum_all, hpow2_le, hswap1, hswap2, hind_eq]

/-! ### 7. Main Goldfeld Prime Supply Theorem -/

private lemma goldfeldPrimes_tails {M : ℕ} (hM : 1 ≤ M) {gap cV C_BV1 : ℝ}
    (hgap : 0 < gap) (hcV : 0 < cV) (hC_BV1 : 0 < C_BV1) :
    ∀ᶠ X : ℝ in atTop,
      ((M : ℝ) * Real.log (M : ℝ) * (2 * X / Real.log X + C_BV1 * X / Real.log X) +
        2 * X * Real.log X / ((Real.log X) ^ 2 / 2)) ≤
        (gap / 8) * (cV / (Real.log ((Real.log X) ^ 2) * (M.totient : ℝ))) * X ∧
      Real.exp 10 ≤ X := by
  have hMt_pos : (0 : ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr hM
  have hll : Tendsto (fun X : ℝ ↦ Real.log ((Real.log X) ^ 2) / Real.log X) atTop (𝓝 0) := by
    have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun X : ℝ ↦ 2 * (Real.log (Real.log X) / (Real.log X) ^ (1 : ℝ))) atTop (𝓝 0) := by
      simpa using (h1.comp Real.tendsto_log_atTop).const_mul 2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (Real.exp 1)] with X hX
    have hlog : 1 < Real.log X := by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hX
    rw [Real.log_pow, Real.rpow_one]; push_cast; ring
  set A₀ : ℝ := (M : ℝ) * Real.log (M : ℝ) * (2 + C_BV1) + 4
  have hA₀_pos : 0 < A₀ := by
    have : 0 ≤ (M : ℝ) * Real.log (M : ℝ) * (2 + C_BV1) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg M) (Real.log_nonneg (by exact_mod_cast hM))) (by positivity)
    linarith
  filter_upwards [
    hll.eventually (eventually_lt_nhds (by positivity : 0 < (gap / 8) * cV / ((M.totient : ℝ) * A₀))),
    eventually_ge_atTop (Real.exp 10)] with X hllX hexp10
  have hX_pos : 0 < X := (Real.exp_pos 10).trans_le hexp10
  have hlog10 : 10 ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 10) hexp10
  refine ⟨?_, hexp10⟩
  have hlogb_pos : 0 < Real.log ((Real.log X) ^ 2) := Real.log_pos (by nlinarith)
  have hlhs_eq : (M : ℝ) * Real.log (M : ℝ) * (2 * X / Real.log X + C_BV1 * X / Real.log X) +
      2 * X * Real.log X / ((Real.log X) ^ 2 / 2) = A₀ * X / Real.log X := by
    dsimp only [A₀]
    have : Real.log X ≠ 0 := by linarith
    field_simp
    ring
  rw [hlhs_eq]
  have h2 : A₀ * (Real.log ((Real.log X) ^ 2) * (M.totient : ℝ)) ≤ (gap / 8) * cV * Real.log X := by
    have hmul := mul_lt_mul_of_pos_right hllX (mul_pos hMt_pos hA₀_pos)
    have hsimp : (gap / 8) * cV / ((M.totient : ℝ) * A₀) * ((M.totient : ℝ) * A₀) = (gap / 8) * cV := by
      field_simp
    rw [hsimp, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)] at hmul
    linarith
  rw [show (gap / 8) * (cV / (Real.log ((Real.log X) ^ 2) * (M.totient : ℝ))) * X =
      ((gap / 8) * cV * X) / (Real.log ((Real.log X) ^ 2) * (M.totient : ℝ)) by ring,
    div_le_div_iff₀ (by linarith) (by positivity)]
  have heq1 : A₀ * X * (Real.log ((Real.log X) ^ 2) * (M.totient : ℝ)) =
      (A₀ * (Real.log ((Real.log X) ^ 2) * (M.totient : ℝ))) * X := by ring
  have heq2 : (gap / 8) * cV * X * Real.log X = ((gap / 8) * cV * Real.log X) * X := by ring
  rw [heq1, heq2]
  exact mul_le_mul_of_nonneg_right h2 hX_pos.le

private lemma goldfeldPrimes_gap_margin {α gap η ε_S h : ℝ}
    (hα_low : 1 / 2 < α) (hα1 : α < 1) (hgap_eq : gap = 1 / 2 - 2 * Real.log ((1 / 2) / (1 - α)))
    (hgap : 0 < gap) (hη : 0 < η) (hη_gap : η ≤ gap / 64)
    (hεS_le : ε_S ≤ gap / 32) (hh_nn : 0 ≤ h / (1 - α)) (hh_small : h / (1 - α) ≤ gap / 32) :
    (1 / 2 - η) + (2 + 2 * ε_S) * (1 + h / (1 - α)) * Real.log ((1 / 2 + 2 * η) / (1 - α)) ≤
    1 - gap / 2 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hlog_shift : Real.log ((1 / 2 + 2 * η) / (1 - α)) ≤
      Real.log ((1 / 2) / (1 - α)) + 4 * η := by
    have heq : (1 / 2 + 2 * η) / (1 - α) = ((1 / 2) / (1 - α)) * (1 + 4 * η) := by ring
    rw [heq, Real.log_mul (by positivity) (by positivity)]
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 4 * η)]
  have hlog0_nn : 0 ≤ Real.log ((1 / 2) / (1 - α)) := by
    apply Real.log_nonneg; rw [one_le_div h1α]; linarith
  have hlog0_le : Real.log ((1 / 2) / (1 - α)) ≤ 1 / 4 := by linarith
  have hlog_tot_le : Real.log ((1 / 2 + 2 * η) / (1 - α)) ≤ 1 / 2 := by linarith
  have hgap_le : gap ≤ 1 / 2 := by linarith
  have hprod_le : (2 + 2 * ε_S) * (1 + h / (1 - α)) ≤ 2 + gap / 4 := by
    have h1 : 2 * ε_S ≤ gap / 16 := by linarith
    have h2 : (2 + 2 * ε_S) * (h / (1 - α)) ≤ 3 * (gap / 32) := by
      have : 2 + 2 * ε_S ≤ 3 := by linarith
      exact mul_le_mul this hh_small hh_nn (by norm_num)
    linarith
  have hlog_tot_nn : 0 ≤ Real.log ((1 / 2 + 2 * η) / (1 - α)) :=
    Real.log_nonneg ((one_le_div h1α).mpr (by linarith))
  have hmain_prod : (2 + 2 * ε_S) * (1 + h / (1 - α)) * Real.log ((1 / 2 + 2 * η) / (1 - α)) ≤
      2 * Real.log ((1 / 2) / (1 - α)) + 8 * η + (gap / 4) * (1 / 2) := by
    have h1 := mul_le_mul_of_nonneg_right hprod_le hlog_tot_nn
    have h2 : (2 + gap / 4) * Real.log ((1 / 2 + 2 * η) / (1 - α)) ≤
        2 * (Real.log ((1 / 2) / (1 - α)) + 4 * η) + (gap / 4) * (1 / 2) := by
      have ha := mul_le_mul_of_nonneg_left hlog_shift (by norm_num : (0 : ℝ) ≤ 2)
      have hb := mul_le_mul_of_nonneg_left hlog_tot_le (by positivity : 0 ≤ gap / 4)
      linarith
    linarith
  linarith

private lemma goldfeldPrimes_Q_ub {M u₀ b : ℕ} {C_BV1 X : ℝ}
    (hX2 : 2 ≤ X) (hli1 : TauCeti.Real.logIntegral X ≤ (1 + 1) * (X / Real.log X))
    (hBV1 : ∑ q ∈ Finset.Icc 1 ⌊X ^ ((1 : ℝ) / 4)⌋₊,
        Nat.maxPrimeCountingLiModErrorInterval X q ≤ C_BV1 * X / (Real.log X) ^ (1 : ℝ)) :
    (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
        q.Prime ∧ q % M = u₀ % M ∧ (q - 1).Coprime (siftProd M b)).card : ℝ) ≤
    2 * X / Real.log X + C_BV1 * X / Real.log X := by
  have hsub : ((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
      q.Prime ∧ q % M = u₀ % M ∧ (q - 1).Coprime (siftProd M b)) ⊆
      (Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦ q.Prime ∧ (q : ℤ) ≡ 0 [ZMOD (1 : ℤ)] := fun q hq ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2.1,
      Int.modEq_one⟩
  have hpi : (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
      q.Prime ∧ q % M = u₀ % M ∧ (q - 1).Coprime (siftProd M b)).card : ℝ) ≤
      (Nat.primeCountingMod X 1 0 : ℝ) := by
    rw [Nat.primeCountingMod_def]; exact Nat.cast_le.mpr (Finset.card_le_card hsub)
  have herr1 := Nat.abs_primeCountingMod_sub_logIntegral_le_maxPrimeCountingLiModErrorInterval
    hX2 le_rfl le_rfl (isCoprime_one_right (x := (0 : ℤ)))
  simp only [Nat.totient_one, Nat.cast_one, div_one] at herr1
  have hE1 : Nat.maxPrimeCountingLiModErrorInterval X 1 ≤ C_BV1 * X / Real.log X := by
    have h1in : (1 : ℕ) ∈ Finset.Icc 1 ⌊X ^ ((1 : ℝ) / 4)⌋₊ :=
      Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by
        push_cast
        exact Real.one_le_rpow (by linarith) (by norm_num))⟩
    have hle := Finset.single_le_sum (fun q _ ↦ Nat.maxPrimeCountingLiModErrorInterval_nonneg X q) h1in
    rw [Real.rpow_one] at hBV1
    exact hle.trans hBV1
  have hli_le : TauCeti.Real.logIntegral X ≤ 2 * X / Real.log X := by
    rw [show (1 + 1) * (X / Real.log X) = 2 * X / Real.log X by ring] at hli1
    exact hli1
  linarith [(abs_le.mp herr1).2]

/-- **Unconditional Goldfeld prime supply theorem**: for every even `M ≥ 2`, coprime residue `u₀`
with bounded `M`-adic valuation in `q - 1`, and every exponent `1 / 2 < α < 1 - (1 / 2) * exp (-1 / 4)`,
there exists `C > 0` such that eventually
`C * X / (log X * log (log X)) ≤ (goldfeldPrimes M u₀ α X).card`. -/
theorem goldfeldPrimes_lower {M u₀ : ℕ} (hM : 1 ≤ M) (h2M : 2 ∣ M) (hcop : u₀.Coprime M)
    (hM_cap : ∀ q : ℕ, q % M = u₀ % M → ∀ p k : ℕ, p.Prime → p ∣ M → p ^ k ∣ q - 1 → p ^ k ≤ M)
    {α : ℝ} (hα_low : 1 / 2 < α) (hα_high : α < 1 - (1 / 2) * Real.exp (-1 / 4)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in Filter.atTop,
      C * X / (Real.log X * Real.log (Real.log X)) ≤ ((goldfeldPrimes M u₀ α X).card : ℝ) := by
  obtain ⟨cV, hcV, hVlow⟩ := siftDensity_lower
  obtain ⟨C_BV1, hC_BV1, hBV1⟩ := (Nat.elliottHalberstamAt_iff _).mp
    (Nat.elliottHalberstamAt_of_lt_half (ϑ := 1 / 4) (by norm_num)) 1 (by norm_num)
  have hMt_pos : (0 : ℝ) < M.totient := by exact_mod_cast Nat.totient_pos.mpr hM
  have hα1 : α < 1 := by linarith [Real.exp_pos (-1 / 4 : ℝ)]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hlog_lt : 2 * Real.log ((1 / 2) / (1 - α)) < 1 / 2 := by
    have h1 : (1 / 2) / (1 - α) < Real.exp (1 / 4) := by
      rw [div_lt_iff₀ h1α]
      have hmul := mul_lt_mul_of_pos_right (show (1 / 2) * Real.exp (-1 / 4) < 1 - α by linarith)
        (Real.exp_pos (1 / 4 : ℝ))
      have heq : (1 / 2) * Real.exp (-1 / 4) * Real.exp (1 / 4) = 1 / 2 := by
        rw [mul_assoc, ← Real.exp_add]; norm_num
      linarith
    have h2 := Real.log_lt_log (by positivity) h1
    rw [Real.log_exp] at h2; linarith
  set gap : ℝ := 1 / 2 - 2 * Real.log ((1 / 2) / (1 - α))
  have hgap : 0 < gap := sub_pos.mpr hlog_lt
  set η : ℝ := min (gap / 64) (1 / 16)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  have hη_le : η ≤ 1 / 16 := min_le_right _ _
  have hη_gap : η ≤ gap / 64 := min_le_left _ _
  set ε_S : ℝ := min (gap / 32) 1
  have hε_S : 0 < ε_S := lt_min (by positivity) zero_lt_one
  set N : ℕ := ⌊32 / (gap * (1 - α))⌋₊ + 1
  have hN : 1 ≤ N := by omega
  have hN_gt : 32 / (gap * (1 - α)) < (N : ℝ) := by
    dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  set h : ℝ := (α - (1 / 2 - 2 * η)) / (N : ℝ)
  have hh_nn : 0 ≤ h / (1 - α) := div_nonneg (div_nonneg (by linarith) hN_pos.le) h1α.le
  have hh_small : h / (1 - α) ≤ gap / 32 := by
    have hnum : α - (1 / 2 - 2 * η) ≤ 1 := by linarith
    have h2 : 1 / ((N : ℝ) * (1 - α)) ≤ gap / 32 := by
      rw [div_le_iff₀ (mul_pos hN_pos h1α)]
      have := (div_lt_iff₀ (mul_pos hgap h1α)).mp hN_gt
      linarith
    calc h / (1 - α) = (α - (1 / 2 - 2 * η)) / ((N : ℝ) * (1 - α)) := by dsimp only [h]; field_simp
      _ ≤ 1 / ((N : ℝ) * (1 - α)) := div_le_div_of_nonneg_right hnum (mul_pos hN_pos h1α).le
      _ ≤ gap / 32 := h2
  have hgap_margin :
      (1 / 2 - η) + (2 + 2 * ε_S) * (1 + h / (1 - α)) * Real.log ((1 / 2 + 2 * η) / (1 - α)) ≤
      1 - gap / 2 :=
    goldfeldPrimes_gap_margin hα_low hα1 rfl hgap hη hη_gap (min_le_left _ _) hh_nn hh_small
  set δ₁ : ℝ := gap / 8
  have hδ₁ : 0 < δ₁ := by positivity
  refine ⟨(gap / 4) * (cV / (2 * (M.totient : ℝ))), by positivity, ?_⟩
  filter_upwards [sifted_primes_log_sum_lower hM h2M hcop hδ₁,
    small_primes_log_sum_upper hM h2M hcop hη hη_le,
    medium_primes_log_sum_upper (u₀ := u₀) hM h2M hη hη_le hα_low hα1 hε_S hN,
    logIntegral_asymptotic_bounds (ε := 1) zero_lt_one,
    goldfeldPrimes_tails hM hgap hcV hC_BV1] with X hlow hsmall hmed hli1 htail
  rcases htail with ⟨htail_le, hexp10⟩
  have hX_pos : 0 < X := (Real.exp_pos 10).trans_le hexp10
  have hX2 : 2 ≤ X := (Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 10))).trans hexp10
  have hlog10 : 10 ≤ Real.log X := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 10) hexp10
  set b := ⌊(Real.log X) ^ 2⌋₊
  have hb3 : 3 ≤ b := Nat.le_floor (by push_cast; nlinarith)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hb_le : (b : ℝ) ≤ (Real.log X) ^ 2 := Nat.floor_le (by positivity)
  have hb_ge : (Real.log X) ^ 2 / 2 ≤ (b : ℝ) := by
    have := Nat.lt_floor_add_one ((Real.log X) ^ 2); nlinarith
  have hQ_ub : (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
      q.Prime ∧ q % M = u₀ % M ∧ (q - 1).Coprime (siftProd M b)).card : ℝ) ≤
      2 * X / Real.log X + C_BV1 * X / Real.log X :=
    goldfeldPrimes_Q_ub hX2 hli1.2 (hBV1 X hX2)
  have hdec := prime_powers_log_decomp (u₀ := u₀) (b := b) (α := α) (η := η) (X := X)
    hM hM_cap (by omega) hX2
  dsimp only at hdec hlow hsmall hmed
  -- Rewrite Q.filter (d ∣ q-1) and Q.filter (∃ P, ...) to match hsmall, hmed, goldfeldPrimes:
  have hsmall_eq :
      (∑ d ∈ (Finset.Icc 1 ⌊X ^ ((1 : ℝ) / 2 - 2 * η)⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ b < d),
        Real.log (d : ℝ) *
          ((((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
              q.Prime ∧ q % M = u₀ % M ∧ (q - 1).Coprime (siftProd M b)).filter fun q ↦ d ∣ q - 1).card : ℝ)) =
      ∑ d ∈ (Finset.Icc 1 ⌊X ^ ((1 : ℝ) / 2 - 2 * η)⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ b < d),
        Real.log (d : ℝ) *
          (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
              q.Prime ∧ q % M = u₀ % M ∧ d ∣ q - 1 ∧ (q - 1).Coprime (siftProd M b)).card : ℝ) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    congr 3; ext q; simp only [Finset.mem_filter]; tauto
  have hmed_eq :
      (∑ d ∈ (Finset.Icc 1 ⌊X ^ α⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ X ^ ((1 : ℝ) / 2 - 2 * η) < (d : ℝ)),
        Real.log (d : ℝ) *
          ((((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
              q.Prime ∧ q % M = u₀ % M ∧ (q - 1).Coprime (siftProd M b)).filter fun q ↦ d ∣ q - 1).card : ℝ)) =
      ∑ d ∈ (Finset.Icc 1 ⌊X ^ α⌋₊).filter (fun d : ℕ ↦ d.Prime ∧ X ^ ((1 : ℝ) / 2 - 2 * η) < (d : ℝ)),
        Real.log (d : ℝ) *
          (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
              q.Prime ∧ q % M = u₀ % M ∧ d ∣ q - 1 ∧ (q - 1).Coprime (siftProd M b)).card : ℝ) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    congr 3; ext q; simp only [Finset.mem_filter]; tauto
  have hgp_eq :
      (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
          q.Prime ∧ q % M = u₀ % M ∧ (q - 1).Coprime (siftProd M b)).filter fun q ↦
        ∃ P : ℕ, P.Prime ∧ P ∣ q - 1 ∧ X ^ α < (P : ℝ)) =
      goldfeldPrimes M u₀ α X := by
    ext q; simp only [goldfeldPrimes, Finset.mem_filter, b]; tauto
  rw [hsmall_eq, hmed_eq, hgp_eq] at hdec
  have hV_ge : cV / Real.log ((Real.log X) ^ 2) ≤ siftDensity M b :=
    (div_le_div_of_nonneg_left hcV.le (Real.log_pos (by exact_mod_cast (by omega : 1 < b)))
      (Real.log_le_log (by exact_mod_cast (by omega : 0 < b)) hb_le)).trans (hVlow M b h2M hb3)
  have htail_V :
      (M : ℝ) * Real.log (M : ℝ) *
        (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
            q.Prime ∧ q % M = u₀ % M ∧ (q - 1).Coprime (siftProd M b)).card : ℝ) +
      2 * X * Real.log X / (b : ℝ) ≤
      (gap / 8) * (siftDensity M b / (M.totient : ℝ)) * X := by
    have h1 : (M : ℝ) * Real.log (M : ℝ) *
          (((Finset.Icc 1 ⌊X⌋₊).filter fun q : ℕ ↦
              q.Prime ∧ q % M = u₀ % M ∧ (q - 1).Coprime (siftProd M b)).card : ℝ) ≤
        (M : ℝ) * Real.log (M : ℝ) * (2 * X / Real.log X + C_BV1 * X / Real.log X) :=
      mul_le_mul_of_nonneg_left hQ_ub
        (mul_nonneg (Nat.cast_nonneg M) (Real.log_nonneg (by exact_mod_cast hM)))
    have h2 : 2 * X * Real.log X / (b : ℝ) ≤ 2 * X * Real.log X / ((Real.log X) ^ 2 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hb_ge
    have h3 : (gap / 8) * (cV / (Real.log ((Real.log X) ^ 2) * (M.totient : ℝ))) * X ≤
        (gap / 8) * (siftDensity M b / (M.totient : ℝ)) * X := by
      have hv : cV / (Real.log ((Real.log X) ^ 2) * (M.totient : ℝ)) ≤
          siftDensity M b / (M.totient : ℝ) := by
        rw [← div_div]; exact div_le_div_of_nonneg_right hV_ge hMt_pos.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity)) hX_pos.le
    linarith only [h1, h2, h3, htail_le]
  have hmain_pos : (gap / 4) * (siftDensity M b / (M.totient : ℝ)) * X ≤
      ((goldfeldPrimes M u₀ α X).card : ℝ) * Real.log X := by
    have hmargin := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hgap_margin (div_nonneg (siftDensity_pos (b := b) h2M).le hMt_pos.le)) hX_pos.le
    have hlow' : (1 - gap / 8) * (siftDensity M b / (M.totient : ℝ)) * X ≤
        ∑ q ∈ (Finset.Icc 1 ⌊X⌋₊).filter (fun q : ℕ ↦
          q.Prime ∧ q % M = u₀ % M ∧ (q - 1).Coprime (siftProd M b)), Real.log ((q - 1 : ℕ) : ℝ) := hlow
    have hmargin' :
        ((1 / 2 - η) + (2 + 2 * ε_S) * (1 + ((α - (1 / 2 - 2 * η)) / (N : ℝ)) / (1 - α)) *
          Real.log ((1 / 2 + 2 * η) / (1 - α))) * (siftDensity M b / (M.totient : ℝ)) * X ≤
        (1 - gap / 2) * (siftDensity M b / (M.totient : ℝ)) * X := hmargin
    linarith only [hlow', hdec, htail_V, hsmall, hmed, hmargin']
  have hV_ll : cV / (2 * Real.log (Real.log X)) ≤ siftDensity M b := by
    have heq : Real.log ((Real.log X) ^ 2) = 2 * Real.log (Real.log X) := by
      rw [Real.log_pow]; push_cast; ring
    rwa [heq] at hV_ge
  have hll_pos : 0 < Real.log (Real.log X) := Real.log_pos (by linarith)
  rw [div_le_iff₀ (mul_pos (by linarith : 0 < Real.log X) hll_pos)]
  calc (gap / 4) * (cV / (2 * (M.totient : ℝ))) * X
      = ((gap / 4) * ((cV / (2 * Real.log (Real.log X))) / (M.totient : ℝ)) * X) *
          Real.log (Real.log X) := by field_simp
    _ ≤ ((gap / 4) * (siftDensity M b / (M.totient : ℝ)) * X) * Real.log (Real.log X) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hV_ll hMt_pos.le) (by positivity))
            hX_pos.le) hll_pos.le
    _ ≤ (((goldfeldPrimes M u₀ α X).card : ℝ) * Real.log X) * Real.log (Real.log X) :=
        mul_le_mul_of_nonneg_right hmain_pos hll_pos.le
    _ = ((goldfeldPrimes M u₀ α X).card : ℝ) * (Real.log X * Real.log (Real.log X)) := by ring

end MersennePrimes.Goldfeld
