module

public import Mathlib.NumberTheory.Chebyshev
public import PaperLib.NumberTheory.ColossallyAbundant.Basic
public import PaperLib.NumberTheory.ColossallyAbundant.RobinClasses
public import RobinLagariasDivisorBounds.CAStructure
public import RobinLagariasDivisorBounds.CertArith
public import RobinLagariasDivisorBounds.ExplicitPsi1Mertens

/-!
# Verified Kernel Certificate for Regime 2 ($100{,}000 \le q \le 200{,}000{,}000$)

Pure-`Nat` kernel-verified certificates (`decide +kernel`) for:
1. $S_2(100{,}000) = \sum_{p \le 100{,}000} p^{-2}$ lower bound (`s2Lb100kVal`).
2. Step-50 checkpoint table `table50` of $\theta(50k)$ and $S_2(50k)$ up to $22{,}000$.
3. 185 geometric intervals covering $100{,}000 \le q \le 200{,}000{,}000$ under `RiemannHypothesis`,
   combining our `abelS2LB` RH lower bound with the RH $\psi$-miracle inequality (`mertensPsiTailUB`).
-/

open Finset Real
open scoped ArithmeticFunction

public section

namespace MathPapers.RobinLagariasDivisorBounds

/-! ### 1. Lower Bound $S_2(100{,}000) = \sum_{p \le 100{,}000} 1 / p^2$ -/

def s2LbStep (n acc : ℕ) : Option ℕ :=
  some (if isPrimeFast n then acc + scale1T / (n * n) else acc)

private def S2LbInv (n acc : ℕ) : Prop :=
  (acc : ℝ) / (scale1T : ℝ) ≤ ∑ p ∈ Nat.primesLE (n - 1), 1 / (p : ℝ) ^ 2

private lemma s2LbStep_sound {hi : ℕ} (hhi : hi ≤ 100000) :
    ∀ n acc out, 2 ≤ n → n ≤ hi → S2LbInv n acc → s2LbStep n acc = some out →
      S2LbInv (n + 1) out := by
  intro n acc out hn2 hn_le hinv hres
  unfold s2LbStep at hres
  rw [Option.some.injEq] at hres
  subst hres
  have hs_pos : (0 : ℝ) < (scale1T : ℝ) := by norm_num [scale1T]
  have hn_100k : n ≤ 100200 := by omega
  by_cases hnp : isPrimeFast n = true
  · rw [ite_eq_left hnp]
    have hn_pr : n.Prime := (isPrimeFast_iff hn_100k).mp hnp
    have hprimes_ins : Nat.primesLE n = insert n (Nat.primesLE (n - 1)) := by
      ext p
      simp only [Nat.mem_primesLE, Finset.mem_insert]
      constructor
      · rintro ⟨hpn, hp_pr⟩
        rcases eq_or_lt_of_le hpn with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨by omega, hp_pr⟩
      · rintro (rfl | ⟨hpn, hp_pr⟩)
        · exact ⟨le_rfl, hn_pr⟩
        · exact ⟨by omega, hp_pr⟩
    have hn_not_mem : n ∉ Nat.primesLE (n - 1) := by
      simp only [Nat.mem_primesLE]; omega
    have hdiv : ((scale1T / (n * n) : ℕ) : ℝ) / (scale1T : ℝ) ≤ 1 / (n : ℝ) ^ 2 := by
      have hnn_pos : 0 < n * n := mul_pos hn_pr.pos hn_pr.pos
      have h1 := nat_div_cast_le scale1T (n * n) hnn_pos
      have hdiv1 : ((scale1T / (n * n) : ℕ) : ℝ) / (scale1T : ℝ) ≤ 1 / ((n * n : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hs_pos (by positivity)]
        rw [le_div_iff₀ (by positivity)] at h1
        simpa [one_mul, mul_comm] using h1
      simpa [Nat.cast_mul, sq] using hdiv1
    dsimp [S2LbInv] at hinv ⊢
    rw [hprimes_ins, Finset.sum_insert hn_not_mem, Nat.cast_add, add_div]
    linarith
  · rw [ite_eq_right hnp]
    have hn_np : ¬ n.Prime := fun hpr ↦ hnp ((isPrimeFast_iff hn_100k).mpr hpr)
    have hprimes_eq : Nat.primesLE n = Nat.primesLE (n - 1) := by
      ext p
      simp only [Nat.mem_primesLE]
      constructor
      · rintro ⟨hpn, hp_pr⟩
        rcases eq_or_lt_of_le hpn with rfl | hlt
        · exact absurd hp_pr hn_np
        · exact ⟨by omega, hp_pr⟩
      · rintro ⟨hpn, hp_pr⟩
        exact ⟨by omega, hp_pr⟩
    dsimp [S2LbInv] at hinv ⊢
    rw [hprimes_eq]
    exact hinv

def s2Lb100kVal : ℕ := 452246612996

private theorem s2Chunk1_ok :
    runRange s2LbStep 20000 15 2 0 = some 452242806065 := by decide +kernel
private theorem s2Chunk2_ok :
    runRange s2LbStep 40000 15 20001 452242806065 = some 452245252629 := by decide +kernel
private theorem s2Chunk3_ok :
    runRange s2LbStep 60000 15 40001 452245252629 = some 452246024701 := by decide +kernel
private theorem s2Chunk4_ok :
    runRange s2LbStep 80000 15 60001 452246024701 = some 452246394368 := by decide +kernel
private theorem s2Chunk5_ok :
    runRange s2LbStep 100000 15 80001 452246394368 = some 452246612996 := by decide +kernel

private theorem s2Lb100k_le :
    (s2Lb100kVal : ℝ) / (scale1T : ℝ) ≤ ∑ p ∈ Nat.primesLE 100000, 1 / (p : ℝ) ^ 2 := by
  have h0 : S2LbInv 2 0 := by
    dsimp [S2LbInv]
    simp
  have h1 := runRange_sound S2LbInv (s2LbStep_sound (hi := 20000) (by omega))
    15 2 0 452242806065 le_rfl (by omega) h0 s2Chunk1_ok
  rw [show min (20000 + 1) (2 + 2 ^ 15) = 20001 by decide] at h1
  have h2 := runRange_sound S2LbInv (s2LbStep_sound (hi := 40000) (by omega))
    15 20001 452242806065 452245252629 (by omega) (by omega) h1 s2Chunk2_ok
  rw [show min (40000 + 1) (20001 + 2 ^ 15) = 40001 by decide] at h2
  have h3 := runRange_sound S2LbInv (s2LbStep_sound (hi := 60000) (by omega))
    15 40001 452245252629 452246024701 (by omega) (by omega) h2 s2Chunk3_ok
  rw [show min (60000 + 1) (40001 + 2 ^ 15) = 60001 by decide] at h3
  have h4 := runRange_sound S2LbInv (s2LbStep_sound (hi := 80000) (by omega))
    15 60001 452246024701 452246394368 (by omega) (by omega) h3 s2Chunk4_ok
  rw [show min (80000 + 1) (60001 + 2 ^ 15) = 80001 by decide] at h4
  have h5 := runRange_sound S2LbInv (s2LbStep_sound (hi := 100000) (by omega))
    15 80001 452246394368 452246612996 (by omega) (by omega) h4 s2Chunk5_ok
  rw [show min (100000 + 1) (80001 + 2 ^ 15) = 100001 by decide] at h5
  simpa [S2LbInv, s2Lb100kVal] using h5

/-! ### 2. Step-50 Table for $\theta$ and $S_2$ up to $22{,}000$ -/

abbrev Table50Entry := ℕ × ℕ × ℕ

def table50Step (n : ℕ) (st : ℕ × ℕ × ℕ × List Table50Entry) :
    Option (ℕ × ℕ × ℕ × List Table50Entry) :=
  let (thLb, thUb, s2Ub, acc) := st
  let (thLb', thUb', s2Ub') :=
    if isPrimeFast n then
      (thLb + logNatLb1T n 5, thUb + logNatUb1T n 5, s2Ub + ceilDivNat scale1T (n * n))
    else (thLb, thUb, s2Ub)
  let acc' := if n % 50 == 0 then (thLb', thUb', s2Ub') :: acc else acc
  some (thLb', thUb', s2Ub', acc')

private def Table50Inv (n : ℕ) (st : ℕ × ℕ × ℕ × List Table50Entry) : Prop :=
  let (thLb, thUb, s2Ub, acc) := st
  1 ≤ n ∧
  (thLb : ℝ) / (scale1T : ℝ) ≤ Chebyshev.theta ((n - 1 : ℕ) : ℝ) ∧
  Chebyshev.theta ((n - 1 : ℕ) : ℝ) ≤ (thUb : ℝ) / (scale1T : ℝ) ∧
  ∑ p ∈ Nat.primesLE (n - 1), 1 / (p : ℝ) ^ 2 ≤ (s2Ub : ℝ) / (scale1T : ℝ) ∧
  ∀ k : ℕ, 50 * k ≤ n - 1 →
    let e := acc.getD ((n - 1) / 50 - k) (0, 0, 0)
    (e.1 : ℝ) / (scale1T : ℝ) ≤ Chebyshev.theta ((50 * k : ℕ) : ℝ) ∧
    Chebyshev.theta ((50 * k : ℕ) : ℝ) ≤ (e.2.1 : ℝ) / (scale1T : ℝ) ∧
    ∑ p ∈ Nat.primesLE (50 * k), 1 / (p : ℝ) ^ 2 ≤ (e.2.2 : ℝ) / (scale1T : ℝ)

private lemma table50Step_sound :
    ∀ n st out, 1 ≤ n → n ≤ 22000 → Table50Inv n st → table50Step n st = some out →
      Table50Inv (n + 1) out := by
  intro n st out hn1 hn_le hinv hres
  rcases st with ⟨thLb, thUb, s2Ub, acc⟩
  rcases hinv with ⟨_, hthLb, hthUb, hs2Ub, htbl⟩
  unfold table50Step at hres
  dsimp only at hres
  have hs_pos : (0 : ℝ) < (scale1T : ℝ) := by norm_num [scale1T]
  set p' : ℕ × ℕ × ℕ :=
    if isPrimeFast n then
      (thLb + logNatLb1T n 5, thUb + logNatUb1T n 5, s2Ub + ceilDivNat scale1T (n * n))
    else (thLb, thUb, s2Ub)
  have hcur : (p'.1 : ℝ) / (scale1T : ℝ) ≤ Chebyshev.theta (n : ℝ) ∧
      Chebyshev.theta (n : ℝ) ≤ (p'.2.1 : ℝ) / (scale1T : ℝ) ∧
      ∑ p ∈ Nat.primesLE n, 1 / (p : ℝ) ^ 2 ≤ (p'.2.2 : ℝ) / (scale1T : ℝ) := by
    by_cases hnp : isPrimeFast n = true
    · have hn_pr : n.Prime := (isPrimeFast_iff (by omega)).mp hnp
      have hp'_eq : p' =
          (thLb + logNatLb1T n 5, thUb + logNatUb1T n 5, s2Ub + ceilDivNat scale1T (n * n)) := by
        dsimp only [p']; exact ite_eq_left hnp
      have hthLb'_eq : p'.1 = thLb + logNatLb1T n 5 := congrArg Prod.fst hp'_eq
      have hthUb'_eq : p'.2.1 = thUb + logNatUb1T n 5 := congrArg (fun x ↦ x.2.1) hp'_eq
      have hs2Ub'_eq : p'.2.2 = s2Ub + ceilDivNat scale1T (n * n) := congrArg (fun x ↦ x.2.2) hp'_eq
      have hprimes_ins : Nat.primesLE n = insert n (Nat.primesLE (n - 1)) := by
        ext p
        simp only [Nat.mem_primesLE, Finset.mem_insert]
        constructor
        · rintro ⟨hpn, hp_pr⟩
          rcases eq_or_lt_of_le hpn with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨by omega, hp_pr⟩
        · rintro (rfl | ⟨hpn, hp_pr⟩)
          · exact ⟨le_rfl, hn_pr⟩
          · exact ⟨by omega, hp_pr⟩
      have hn_not_mem : n ∉ Nat.primesLE (n - 1) := by
        simp only [Nat.mem_primesLE]; omega
      have hth_n : Chebyshev.theta (n : ℝ) =
          Chebyshev.theta ((n - 1 : ℕ) : ℝ) + Real.log (n : ℝ) := by
        rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
          hprimes_ins, Finset.sum_insert hn_not_mem, add_comm]
      have hlb_n := logNatLb1T_le hn_pr.pos (K := 5)
      have hub_n := le_logNatUb1T hn_pr.pos (K := 5) (by norm_num)
      have hs2_n : 1 / (n : ℝ) ^ 2 ≤ ((ceilDivNat scale1T (n * n) : ℕ) : ℝ) / (scale1T : ℝ) := by
        have hnn_pos : 0 < n * n := mul_pos hn_pr.pos hn_pr.pos
        have h1 := nat_le_ceilDiv_cast scale1T (n * n) hnn_pos
        have h2 : 1 / ((n * n : ℕ) : ℝ) ≤ ((ceilDivNat scale1T (n * n) : ℕ) : ℝ) / (scale1T : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hs_pos]
          rw [div_le_iff₀ (by positivity)] at h1
          simpa [one_mul, mul_comm] using h1
        simpa [Nat.cast_mul, sq] using h2
      refine ⟨?_, ?_, ?_⟩
      · rw [hthLb'_eq, hth_n, Nat.cast_add, add_div]; linarith
      · rw [hthUb'_eq, hth_n, Nat.cast_add, add_div]; linarith
      · rw [hs2Ub'_eq, hprimes_ins, Finset.sum_insert hn_not_mem, Nat.cast_add, add_div]; linarith
    · have hn_np : ¬ n.Prime := fun hpr ↦ hnp ((isPrimeFast_iff (by omega)).mpr hpr)
      have hp'_eq : p' = (thLb, thUb, s2Ub) := by
        dsimp only [p']; exact ite_eq_right hnp
      have hthLb'_eq : p'.1 = thLb := congrArg Prod.fst hp'_eq
      have hthUb'_eq : p'.2.1 = thUb := congrArg (fun x ↦ x.2.1) hp'_eq
      have hs2Ub'_eq : p'.2.2 = s2Ub := congrArg (fun x ↦ x.2.2) hp'_eq
      have hprimes_eq : Nat.primesLE n = Nat.primesLE (n - 1) := by
        ext p
        simp only [Nat.mem_primesLE]
        constructor
        · rintro ⟨hpn, hp_pr⟩
          rcases eq_or_lt_of_le hpn with rfl | hlt
          · exact absurd hp_pr hn_np
          · exact ⟨by omega, hp_pr⟩
        · rintro ⟨hpn, hp_pr⟩
          exact ⟨by omega, hp_pr⟩
      have hth_n : Chebyshev.theta (n : ℝ) = Chebyshev.theta ((n - 1 : ℕ) : ℝ) := by
        rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log, hprimes_eq]
      refine ⟨?_, ?_, ?_⟩
      · rw [hthLb'_eq, hth_n]; exact hthLb
      · rw [hthUb'_eq, hth_n]; exact hthUb
      · rw [hs2Ub'_eq, hprimes_eq]; exact hs2Ub
  rw [Option.some.injEq] at hres
  subst hres
  refine ⟨by omega, ?_, ?_, ?_, fun k hk ↦ ?_⟩
  · simpa [Nat.add_sub_cancel] using hcur.1
  · simpa [Nat.add_sub_cancel] using hcur.2.1
  · simpa [Nat.add_sub_cancel] using hcur.2.2
  · simp only [Nat.add_sub_cancel] at hk ⊢
    by_cases hmod : (n % 50 == 0) = true
    · rw [ite_eq_left hmod]
      have hdiv : n % 50 = 0 := beq_iff_eq.mp hmod
      have hk_le : k ≤ n / 50 := Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
      rcases eq_or_lt_of_le hk_le with rfl | hk_lt
      · have h50k : 50 * (n / 50) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)
        rw [Nat.sub_self, List.getD_cons_zero, h50k]
        exact ⟨hcur.1, hcur.2.1, hcur.2.2⟩
      · have hsub_gt : (n - 1) / 50 + 1 = n / 50 := by omega
        have hstep_sub : n / 50 - k = ((n - 1) / 50 - k) + 1 := by omega
        rw [hstep_sub, List.getD_cons_succ]
        exact htbl k (by omega)
    · rw [ite_eq_right hmod]
      have hne : n % 50 ≠ 0 := fun h ↦ hmod (beq_iff_eq.mpr h)
      have hdiv_eq : n / 50 = (n - 1) / 50 := by omega
      have h50_lt : 50 * k < n := by
        rcases eq_or_lt_of_le hk with heq | hlt
        · exfalso; exact hne (by rw [← heq]; simp)
        · exact hlt
      rw [hdiv_eq]
      exact htbl k (by omega)

/-! ### 3. Analytically Monotonicity and Pure-`Nat` RH $\psi$-Miracle Bounds -/

private lemma mertensPsiTailUB_antitone {a b : ℝ} (ha : 100 ≤ a) (hab : a ≤ b) :
    mertensPsiTailUB b ≤ mertensPsiTailUB a := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have ha1 : 1 < a := by linarith
  have hb1 : 1 < b := by linarith
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  have hsq_le : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have hpart1_eq : ∀ q : ℝ, 1 < q →
      psi1ErrRH q * mertensWeight q =
        (47 / 1000 : ℝ) * ((Real.sqrt q * Real.log q)⁻¹ + (Real.sqrt q * (Real.log q) ^ 2)⁻¹) +
        (184 / 100 : ℝ) * ((q * Real.log q)⁻¹ + (q * (Real.log q) ^ 2)⁻¹) +
        18 * ((q ^ 2 * Real.log q)⁻¹ + (q ^ 2 * (Real.log q) ^ 2)⁻¹) := fun q hq ↦ by
    have hq0 : 0 < q := by linarith
    have hlt : 0 < Real.log q := Real.log_pos hq
    have hsq0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
    have hs_ne : Real.sqrt q ≠ 0 := hsq0.ne'
    have hpow : q ^ ((3 : ℝ) / 2) = q * Real.sqrt q := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hq0, Real.rpow_one,
        Real.sqrt_eq_rpow]
    have ht1 : q * Real.sqrt q * (Real.log q + 1) / (q ^ 2 * (Real.log q) ^ 2) =
        (Real.sqrt q * Real.log q)⁻¹ + (Real.sqrt q * (Real.log q) ^ 2)⁻¹ := by
      field_simp [hq0.ne', hs_ne, hlt.ne']
      ring_nf
      rw [Real.sq_sqrt hq0.le]
    have ht2 : q * (Real.log q + 1) / (q ^ 2 * (Real.log q) ^ 2) =
        (q * Real.log q)⁻¹ + (q * (Real.log q) ^ 2)⁻¹ := by
      field_simp [hq0.ne', hlt.ne']
    have ht3 : (Real.log q + 1) / (q ^ 2 * (Real.log q) ^ 2) =
        (q ^ 2 * Real.log q)⁻¹ + (q ^ 2 * (Real.log q) ^ 2)⁻¹ := by
      field_simp [hq0.ne', hlt.ne']
    unfold psi1ErrRH mertensWeight
    rw [hpow]
    calc ((47 / 1000 : ℝ) * (q * Real.sqrt q) + (184 / 100 : ℝ) * q + 18) *
          ((Real.log q + 1) / (q ^ 2 * (Real.log q) ^ 2))
        = (47 / 1000 : ℝ) * (q * Real.sqrt q * (Real.log q + 1) / (q ^ 2 * (Real.log q) ^ 2)) +
          (184 / 100 : ℝ) * (q * (Real.log q + 1) / (q ^ 2 * (Real.log q) ^ 2)) +
          18 * ((Real.log q + 1) / (q ^ 2 * (Real.log q) ^ 2)) := by ring
      _ = _ := by rw [ht1, ht2, ht3]
  have hla_pos : 0 < Real.log a := Real.log_pos ha1
  have hlb_pos : 0 < Real.log b := Real.log_pos hb1
  have hsqa_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
  have h1 : psi1ErrRH b * mertensWeight b ≤ psi1ErrRH a * mertensWeight a := by
    rw [hpart1_eq a ha1, hpart1_eq b hb1]
    gcongr
  have h2a : (2 + 3 / Real.log b + 2 / (Real.log b) ^ 2) / Real.log b ≤
      (2 + 3 / Real.log a + 2 / (Real.log a) ^ 2) / Real.log a := by
    gcongr
  have h2b : (94 / 1000 : ℝ) / Real.sqrt b + (184 / 100 : ℝ) / b + 9 / b ^ 2 ≤
      (94 / 1000 : ℝ) / Real.sqrt a + (184 / 100 : ℝ) / a + 9 / a ^ 2 := by
    gcongr
  have hla_nn : 0 ≤ Real.log a := (Real.log_pos ha1).le
  have h2a_nn : 0 ≤ (2 + 3 / Real.log a + 2 / (Real.log a) ^ 2) / Real.log a :=
    div_nonneg (by positivity) hla_nn
  have h2 : ((2 + 3 / Real.log b + 2 / (Real.log b) ^ 2) / Real.log b) *
      ((94 / 1000 : ℝ) / Real.sqrt b + (184 / 100 : ℝ) / b + 9 / b ^ 2) ≤
      ((2 + 3 / Real.log a + 2 / (Real.log a) ^ 2) / Real.log a) *
      ((94 / 1000 : ℝ) / Real.sqrt a + (184 / 100 : ℝ) / a + 9 / a ^ 2) :=
    mul_le_mul h2a h2b (by positivity) h2a_nn
  unfold mertensPsiTailUB
  linarith

private lemma sub_inv_sq_antitone {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    1 / b - 1 / b ^ 2 ≤ 1 / a - 1 / a ^ 2 := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  rw [← sub_nonneg]
  have hid : (1 / a - 1 / a ^ 2) - (1 / b - 1 / b ^ 2) =
      (b - a) * (a * b - a - b) / (a ^ 2 * b ^ 2) := by
    field_simp [ha0.ne', hb0.ne']
    ring
  rw [hid]
  have hprod : a + b ≤ a * b := by nlinarith
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)

def psi1ErrUbNat (B : ℕ) : ℕ :=
  ceilDivNat (47 * B * ceilSqrt B + 1840 * B) 1000 + 18

def psiErr1000Ub (B : ℕ) : ℕ :=
  2000 * ceilSqrt (psi1ErrUbNat B) + 94 * ceilSqrt B + 1840

def bpUbNat (B : ℕ) : ℕ :=
  B + ceilDivNat (23 * psiErr1000Ub B) 10000 + 10 * ceilSqrt B

private lemma psi1ErrRH_le_nat (B : ℕ) :
    psi1ErrRH (B : ℝ) ≤ (psi1ErrUbNat B : ℝ) := by
  have hB0 : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hpow : (B : ℝ) ^ ((3 : ℝ) / 2) = (B : ℝ) * Real.sqrt (B : ℝ) := by
    rcases eq_or_lt_of_le hB0 with h0 | hpos
    · have : B = 0 := by exact_mod_cast h0.symm
      subst this; simp [Real.zero_rpow]
    · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
        Real.sqrt_eq_rpow]
  have h1 := sqrt_le_ceilSqrt B
  have h2 := nat_le_ceilDiv_cast (47 * B * ceilSqrt B + 1840 * B) 1000 (by norm_num)
  unfold psi1ErrRH psi1ErrUbNat
  rw [Nat.cast_add, hpow]
  push_cast at h2 ⊢
  nlinarith

private lemma psiErrRH_le_nat (B : ℕ) :
    psiErrRH (B : ℝ) ≤ (psiErr1000Ub B : ℝ) / 1000 := by
  have h1 : Real.sqrt (psi1ErrRH (B : ℝ)) ≤ (ceilSqrt (psi1ErrUbNat B) : ℝ) :=
    (Real.sqrt_le_sqrt (psi1ErrRH_le_nat B)).trans (sqrt_le_ceilSqrt (psi1ErrUbNat B))
  have h2 : Real.sqrt (B : ℝ) ≤ (ceilSqrt B : ℝ) := sqrt_le_ceilSqrt B
  unfold psiErrRH psiErr1000Ub
  push_cast
  linarith

private lemma nextPrime_le_bpUbNat (hRH : RiemannHypothesis) {B : ℕ} (hB : 10000 ≤ B) :
    (Nat.nextPrime B : ℝ) ≤ (bpUbNat B : ℝ) := by
  have h1 := nextPrime_le_of_rh hRH hB
  have h2 := psiErrRH_le_nat B
  have h3 : Real.sqrt (B : ℝ) ≤ (ceilSqrt B : ℝ) := sqrt_le_ceilSqrt B
  have h4 := nat_le_ceilDiv_cast (23 * psiErr1000Ub B) 10000 (by norm_num)
  unfold bpUbNat
  push_cast at h4 ⊢
  linarith

def mertensPsiTailUBNat1T (A : ℕ) : ℕ :=
  let lLb := logNatLb1T A 5
  let lUb := logNatUb1T A 5
  let e1 := psi1ErrUbNat A
  let t1 := ceilDivNat (scale1T * scale1T * e1 * (lUb + scale1T)) (A * A * lLb * lLb)
  let numF := 2 * lLb * lLb + 3 * scale1T * lLb + 2 * scale1T * scale1T
  let sqA := Nat.sqrt A
  let e2Num := 94 * A * A + 1840 * sqA * A + 9000 * sqA
  let e2Den := 1000 * sqA * A * A
  let t2 := ceilDivNat (scale1T * scale1T * numF * e2Num) (lLb * lLb * lLb * e2Den)
  t1 + t2

private lemma mertensPsiTailUB_le_nat {A : ℕ} (hA : 100 ≤ A) :
    mertensPsiTailUB (A : ℝ) ≤ (mertensPsiTailUBNat1T A : ℝ) / (scale1T : ℝ) := by
  have hA_nat : 0 < A := by omega
  have hA0 : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA_nat
  have hA1 : (1 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 1 < A)
  have hs_pos : (0 : ℝ) < (scale1T : ℝ) := by norm_num [scale1T]
  set lLb := logNatLb1T A 5
  set lUb := logNatUb1T A 5
  set e1 := psi1ErrUbNat A
  have hl_2T : 2 * scale1T ≤ lLb := logNatLb1T_ge_2T hA
  have hlLb_nat : 0 < lLb := by unfold scale1T at hl_2T; omega
  have hlLb_pos : (0 : ℝ) < (lLb : ℝ) := by exact_mod_cast hlLb_nat
  have hl_lb : (lLb : ℝ) / (scale1T : ℝ) ≤ Real.log (A : ℝ) := logNatLb1T_le (by omega)
  have hl_ub : Real.log (A : ℝ) ≤ (lUb : ℝ) / (scale1T : ℝ) := le_logNatUb1T (by omega) (by omega)
  have hw_le : mertensWeight (A : ℝ) ≤
      (scale1T : ℝ) * ((lUb : ℝ) + (scale1T : ℝ)) / ((A : ℝ) ^ 2 * (lLb : ℝ) ^ 2) := by
    unfold mertensWeight
    have hnum : Real.log (A : ℝ) + 1 ≤ ((lUb : ℝ) + (scale1T : ℝ)) / (scale1T : ℝ) := by
      rw [add_div, div_self hs_pos.ne']; linarith
    have hden : ((A : ℝ) ^ 2 * (lLb : ℝ) ^ 2) / (scale1T : ℝ) ^ 2 ≤ (A : ℝ) ^ 2 * (Real.log (A : ℝ)) ^ 2 := by
      have hsq : ((lLb : ℝ) / (scale1T : ℝ)) ^ 2 ≤ (Real.log (A : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hl_lb 2
      rw [div_pow] at hsq
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have hdiv1 := div_le_div₀ (by positivity) hnum (by positivity) hden
    refine hdiv1.trans_eq ?_
    field_simp [hs_pos.ne', hA0.ne', hlLb_pos.ne']
  have he1 := psi1ErrRH_le_nat A
  have ht1 : psi1ErrRH (A : ℝ) * mertensWeight (A : ℝ) ≤
      ((ceilDivNat (scale1T * scale1T * e1 * (lUb + scale1T)) (A * A * lLb * lLb) : ℕ) : ℝ) /
        (scale1T : ℝ) := by
    have hm1 := mul_le_mul he1 hw_le (mertensWeight_pos hA1).le (by positivity)
    have hden_pos : 0 < A * A * lLb * lLb :=
      mul_pos (mul_pos (mul_pos hA_nat hA_nat) hlLb_nat) hlLb_nat
    have hceil := nat_le_ceilDiv_cast (scale1T * scale1T * e1 * (lUb + scale1T)) (A * A * lLb * lLb) hden_pos
    have hm2 : (e1 : ℝ) * ((scale1T : ℝ) * ((lUb : ℝ) + (scale1T : ℝ)) /
        ((A : ℝ) ^ 2 * (lLb : ℝ) ^ 2)) ≤
        ((ceilDivNat (scale1T * scale1T * e1 * (lUb + scale1T)) (A * A * lLb * lLb) : ℕ) : ℝ) /
          (scale1T : ℝ) := by
      rw [mul_div_assoc', le_div_iff₀ hs_pos]
      push_cast at hceil
      have heq : (e1 : ℝ) * ((scale1T : ℝ) * ((lUb : ℝ) + (scale1T : ℝ))) * (scale1T : ℝ) =
          (scale1T : ℝ) * (scale1T : ℝ) * (e1 : ℝ) * ((lUb : ℝ) + (scale1T : ℝ)) := by ring
      have hden_eq : ((A : ℝ) ^ 2 * (lLb : ℝ) ^ 2) =
          (A : ℝ) * (A : ℝ) * (lLb : ℝ) * (lLb : ℝ) := by ring
      rw [div_mul_eq_mul_div, heq, hden_eq]
      exact hceil
    exact hm1.trans hm2
  set sqA := Nat.sqrt A
  have hsqA_pos : 0 < sqA := by
    dsimp [sqA]
    exact Nat.sqrt_pos.mpr hA_nat
  have hsqA_le : (sqA : ℝ) ≤ Real.sqrt (A : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (by simpa [sq] using Nat.sqrt_le A))
  have hfac_le : (2 + 3 / Real.log (A : ℝ) + 2 / (Real.log (A : ℝ)) ^ 2) / Real.log (A : ℝ) ≤
      (scale1T : ℝ) * ((2 * (lLb : ℝ) ^ 2 + 3 * (scale1T : ℝ) * (lLb : ℝ) +
        2 * (scale1T : ℝ) ^ 2) / (lLb : ℝ) ^ 3) := by
    have h1 : (2 + 3 / Real.log (A : ℝ) + 2 / (Real.log (A : ℝ)) ^ 2) / Real.log (A : ℝ) ≤
        (2 + 3 / ((lLb : ℝ) / (scale1T : ℝ)) + 2 / ((lLb : ℝ) / (scale1T : ℝ)) ^ 2) /
          ((lLb : ℝ) / (scale1T : ℝ)) := by
      gcongr
    refine h1.trans_eq ?_
    field_simp [hs_pos.ne', hlLb_pos.ne']
  have herr_le : (94 / 1000 : ℝ) / Real.sqrt (A : ℝ) + (184 / 100 : ℝ) / (A : ℝ) + 9 / (A : ℝ) ^ 2 ≤
      ((94 * (A : ℝ) ^ 2 + 1840 * (sqA : ℝ) * (A : ℝ) + 9000 * (sqA : ℝ)) /
        (1000 * (sqA : ℝ) * (A : ℝ) ^ 2)) := by
    have h0 : (94 / 1000 : ℝ) / Real.sqrt (A : ℝ) + (184 / 100 : ℝ) / (A : ℝ) + 9 / (A : ℝ) ^ 2 ≤
        (94 / 1000 : ℝ) / (sqA : ℝ) + (184 / 100 : ℝ) / (A : ℝ) + 9 / (A : ℝ) ^ 2 := by
      gcongr
    refine h0.trans_eq ?_
    have hsqA_r : (sqA : ℝ) ≠ 0 := by exact_mod_cast hsqA_pos.ne'
    field_simp [hsqA_r, hA0.ne']
    ring
  have ht2 : ((2 + 3 / Real.log (A : ℝ) + 2 / (Real.log (A : ℝ)) ^ 2) / Real.log (A : ℝ)) *
      ((94 / 1000 : ℝ) / Real.sqrt (A : ℝ) + (184 / 100 : ℝ) / (A : ℝ) + 9 / (A : ℝ) ^ 2) ≤
      ((ceilDivNat (scale1T * scale1T *
        (2 * lLb * lLb + 3 * scale1T * lLb + 2 * scale1T * scale1T) *
        (94 * A * A + 1840 * sqA * A + 9000 * sqA))
        (lLb * lLb * lLb * (1000 * sqA * A * A)) : ℕ) : ℝ) / (scale1T : ℝ) := by
    have hden_pos : 0 < lLb * lLb * lLb * (1000 * sqA * A * A) :=
      mul_pos (mul_pos (mul_pos hlLb_nat hlLb_nat) hlLb_nat)
        (mul_pos (mul_pos (mul_pos (by norm_num) hsqA_pos) hA_nat) hA_nat)
    have hceil := nat_le_ceilDiv_cast
      (scale1T * scale1T * (2 * lLb * lLb + 3 * scale1T * lLb + 2 * scale1T * scale1T) *
        (94 * A * A + 1840 * sqA * A + 9000 * sqA))
      (lLb * lLb * lLb * (1000 * sqA * A * A)) hden_pos
    have hm := mul_le_mul hfac_le herr_le (by positivity) (by positivity)
    refine hm.trans ?_
    rw [le_div_iff₀ hs_pos]
    push_cast at hceil
    have hident : (scale1T : ℝ) * ((2 * (lLb : ℝ) ^ 2 + 3 * (scale1T : ℝ) * (lLb : ℝ) +
        2 * (scale1T : ℝ) ^ 2) / (lLb : ℝ) ^ 3) *
        ((94 * (A : ℝ) ^ 2 + 1840 * (sqA : ℝ) * (A : ℝ) + 9000 * (sqA : ℝ)) /
          (1000 * (sqA : ℝ) * (A : ℝ) ^ 2)) * (scale1T : ℝ) =
        ((scale1T : ℝ) * (scale1T : ℝ) *
          (2 * (lLb : ℝ) * (lLb : ℝ) + 3 * (scale1T : ℝ) * (lLb : ℝ) + 2 * (scale1T : ℝ) * (scale1T : ℝ)) *
          (94 * (A : ℝ) * (A : ℝ) + 1840 * (sqA : ℝ) * (A : ℝ) + 9000 * (sqA : ℝ))) /
          ((lLb : ℝ) * (lLb : ℝ) * (lLb : ℝ) * (1000 * (sqA : ℝ) * (A : ℝ) * (A : ℝ))) := by
      ring
    rw [hident]
    exact hceil
  unfold mertensPsiTailUB mertensPsiTailUBNat1T
  dsimp only
  conv_rhs => rw [Nat.cast_add, add_div]
  exact add_le_add ht1 ht2

def abelNatLB (y A : ℕ) : ℕ :=
  let lyLb := logNatLb1T y 5
  let lyUb := logNatUb1T y 5
  let lALb := logNatLb1T A 5
  let m1 := (scale1T * scale1T * (lyUb - scale1T)) / (y * lyUb * lyUb)
  let m2 := ceilDivNat (scale1T * scale1T * (lALb - scale1T)) (A * lALb * lALb)
  let y14 := Nat.sqrt (Nat.sqrt y)
  let y12 := Nat.sqrt y
  let A14 := Nat.sqrt (Nat.sqrt A)
  let A12 := Nat.sqrt A
  let numEf := 2 * lyLb + scale1T
  let ie1 := ceilDivNat (scale1T * scale1T * numEf * 1736) (lyLb * lyLb * 5000 * y * y14)
  let ie2 := ceilDivNat (scale1T * scale1T * numEf * 20394) (lyLb * lyLb * 3000 * y * y12)
  let ie3 := ceilDivNat (scale1T * scale1T * numEf * 10326) (lyLb * lyLb * 2000 * y * y)
  let bq1 := ceilDivNat (scale1T * scale1T * 434) (lALb * 1000 * A * A14)
  let bq2 := ceilDivNat (scale1T * scale1T * 10197) (lALb * 1000 * A * A12)
  let bq3 := ceilDivNat (scale1T * scale1T * 10326) (lALb * 1000 * A * A)
  let by1 := ceilDivNat (scale1T * scale1T * 434) (lyLb * 1000 * y * y14)
  let by2 := ceilDivNat (scale1T * scale1T * 2807) (lyLb * 1000 * y * y12)
  let by3 := ceilDivNat (scale1T * scale1T * 10326) (lyLb * 1000 * y * y)
  m1 - (m2 + ie1 + ie2 + ie3 + bq1 + bq2 + bq3 + by1 + by2 + by3)

private lemma rpow_neg_five_fourths_le {k : ℕ} (hk : 16 ≤ k) :
    (k : ℝ) ^ (-(5 / 4 : ℝ)) ≤ ((k : ℝ) * (Nat.sqrt (Nat.sqrt k) : ℝ))⁻¹ := by
  set r4 := Nat.sqrt (Nat.sqrt k)
  have hr4_pos : 0 < r4 := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (by omega))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hr4_4 : (r4 : ℝ) ^ 4 ≤ (k : ℝ) := by
    have h1 : r4 * r4 ≤ Nat.sqrt k := Nat.sqrt_le _
    have h2 : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le _
    have h4 : r4 ^ 4 ≤ k := by nlinarith
    exact_mod_cast h4
  have hprod4 : ((k : ℝ) * (r4 : ℝ)) ^ (4 : ℝ) ≤ ((k : ℝ) ^ ((5 : ℝ) / 4)) ^ (4 : ℝ) := by
    calc ((k : ℝ) * (r4 : ℝ)) ^ (4 : ℝ)
        = ((k : ℝ) * (r4 : ℝ)) ^ (4 : ℕ) := by norm_cast
      _ = (k : ℝ) ^ 4 * (r4 : ℝ) ^ 4 := mul_pow _ _ 4
      _ ≤ (k : ℝ) ^ 4 * (k : ℝ) := mul_le_mul_of_nonneg_left hr4_4 (by positivity)
      _ = (k : ℝ) ^ (5 : ℕ) := by ring
      _ = (k : ℝ) ^ (((5 : ℝ) / 4) * (4 : ℝ)) := by norm_num
      _ = ((k : ℝ) ^ ((5 : ℝ) / 4)) ^ (4 : ℝ) := Real.rpow_mul hk_pos.le _ _
  have hle : (k : ℝ) * (r4 : ℝ) ≤ (k : ℝ) ^ ((5 : ℝ) / 4) := by
    have hp := Real.rpow_le_rpow (by positivity) hprod4 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)] at hp
    simpa using hp
  rw [Real.rpow_neg hk_pos.le]
  exact inv_anti₀ (by positivity) hle

private lemma rpow_neg_three_halves_le {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ (-(3 / 2 : ℝ)) ≤ ((k : ℝ) * (Nat.sqrt k : ℝ))⁻¹ := by
  set r2 := Nat.sqrt k
  have hr2_pos : 0 < r2 := Nat.sqrt_pos.mpr hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hr2_le : (r2 : ℝ) ≤ Real.sqrt (k : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (by simpa [sq] using Nat.sqrt_le k))
  have hrpow : (k : ℝ) ^ ((3 : ℝ) / 2) = (k : ℝ) * Real.sqrt (k : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hk_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [Real.rpow_neg hk_pos.le, hrpow]
  exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hr2_le hk_pos.le)

private lemma abelNatLB_le {y A : ℕ} (hy : 100 ≤ y) (hyA : y ≤ A) (hpos : 0 < abelNatLB y A) :
    ((abelNatLB y A : ℕ) : ℝ) / (scale1T : ℝ) ≤ abelS2LB (y : ℝ) (A : ℝ) := by
  have hs_pos : (0 : ℝ) < (scale1T : ℝ) := by norm_num [scale1T]
  have hy_nat : 0 < y := by omega
  have hA_nat : 0 < A := by omega
  have hy0 : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy_nat
  have hA0 : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA_nat
  set lyLb := logNatLb1T y 5
  set lyUb := logNatUb1T y 5
  set lALb := logNatLb1T A 5
  have hly_2T : 2 * scale1T ≤ lyLb := logNatLb1T_ge_2T hy
  have hlA_2T : 2 * scale1T ≤ lALb := logNatLb1T_ge_2T (by omega)
  have hlyLb_nat : 0 < lyLb := by unfold scale1T at hly_2T; omega
  have hlALb_nat : 0 < lALb := by unfold scale1T at hlA_2T; omega
  have hly_lb : (lyLb : ℝ) / (scale1T : ℝ) ≤ Real.log (y : ℝ) := logNatLb1T_le (by omega)
  have hly_ub : Real.log (y : ℝ) ≤ (lyUb : ℝ) / (scale1T : ℝ) := le_logNatUb1T (by omega) (by omega)
  have hlA_lb : (lALb : ℝ) / (scale1T : ℝ) ≤ Real.log (A : ℝ) := logNatLb1T_le (by omega)
  have h2_logy : (2 : ℝ) ≤ Real.log (y : ℝ) := by
    have h1 : (2 : ℝ) ≤ (lyLb : ℝ) / (scale1T : ℝ) := by
      rw [le_div_iff₀ hs_pos]; exact_mod_cast hly_2T
    linarith
  have h2_lyUb : (2 : ℝ) ≤ (lyUb : ℝ) / (scale1T : ℝ) := h2_logy.trans hly_ub
  have h2_lALb : (2 : ℝ) ≤ (lALb : ℝ) / (scale1T : ℝ) := by
    rw [le_div_iff₀ hs_pos]; exact_mod_cast hlA_2T
  have hlyLb_pos : (0 : ℝ) < (lyLb : ℝ) := by exact_mod_cast hlyLb_nat
  have hlALb_pos : (0 : ℝ) < (lALb : ℝ) := by exact_mod_cast hlALb_nat
  have hlyUb_ge : scale1T ≤ lyUb := by
    have h1 : (2 : ℝ) * (scale1T : ℝ) ≤ (lyUb : ℝ) := (le_div_iff₀ hs_pos).mp h2_lyUb
    have h2 : 2 * scale1T ≤ lyUb := by exact_mod_cast h1
    omega
  have hlyUb_nat : 0 < lyUb := by unfold scale1T at hlyUb_ge; omega
  have hlyUb_pos : (0 : ℝ) < (lyUb : ℝ) := by exact_mod_cast hlyUb_nat
  have hlALb_ge : scale1T ≤ lALb := by omega
  set m1 := (scale1T * scale1T * (lyUb - scale1T)) / (y * lyUb * lyUb)
  set m2 := ceilDivNat (scale1T * scale1T * (lALb - scale1T)) (A * lALb * lALb)
  set y14 := Nat.sqrt (Nat.sqrt y)
  set y12 := Nat.sqrt y
  set A14 := Nat.sqrt (Nat.sqrt A)
  set A12 := Nat.sqrt A
  set numEf := 2 * lyLb + scale1T
  set ie1 := ceilDivNat (scale1T * scale1T * numEf * 1736) (lyLb * lyLb * 5000 * y * y14)
  set ie2 := ceilDivNat (scale1T * scale1T * numEf * 20394) (lyLb * lyLb * 3000 * y * y12)
  set ie3 := ceilDivNat (scale1T * scale1T * numEf * 10326) (lyLb * lyLb * 2000 * y * y)
  set bq1 := ceilDivNat (scale1T * scale1T * 434) (lALb * 1000 * A * A14)
  set bq2 := ceilDivNat (scale1T * scale1T * 10197) (lALb * 1000 * A * A12)
  set bq3 := ceilDivNat (scale1T * scale1T * 10326) (lALb * 1000 * A * A)
  set by1 := ceilDivNat (scale1T * scale1T * 434) (lyLb * 1000 * y * y14)
  set by2 := ceilDivNat (scale1T * scale1T * 2807) (lyLb * 1000 * y * y12)
  set by3 := ceilDivNat (scale1T * scale1T * 10326) (lyLb * 1000 * y * y)
  set sub := m2 + ie1 + ie2 + ie3 + bq1 + bq2 + bq3 + by1 + by2 + by3
  have hsub_le : sub ≤ m1 := by
    change 0 < m1 - sub at hpos
    omega
  have hm1_le : (m1 : ℝ) / (scale1T : ℝ) ≤
      1 / ((y : ℝ) * Real.log (y : ℝ)) - 1 / ((y : ℝ) * (Real.log (y : ℝ)) ^ 2) := by
    have hanti := sub_inv_sq_antitone h2_logy hly_ub
    have hdiv_y := div_le_div_of_nonneg_right hanti hy0.le
    have hleft_eq : (1 / ((lyUb : ℝ) / (scale1T : ℝ)) - 1 / ((lyUb : ℝ) / (scale1T : ℝ)) ^ 2) / (y : ℝ) =
        ((scale1T : ℝ) * (scale1T : ℝ) * ((lyUb : ℝ) - (scale1T : ℝ)) /
          ((y : ℝ) * (lyUb : ℝ) * (lyUb : ℝ))) / (scale1T : ℝ) := by
      field_simp [hs_pos.ne', hy0.ne', hlyUb_pos.ne']
    have hright_eq : (1 / Real.log (y : ℝ) - 1 / (Real.log (y : ℝ)) ^ 2) / (y : ℝ) =
        1 / ((y : ℝ) * Real.log (y : ℝ)) - 1 / ((y : ℝ) * (Real.log (y : ℝ)) ^ 2) := by
      ring
    have hden_pos : 0 < y * lyUb * lyUb := mul_pos (mul_pos hy_nat hlyUb_nat) hlyUb_nat
    have hcast := nat_div_cast_le (scale1T * scale1T * (lyUb - scale1T)) (y * lyUb * lyUb) hden_pos
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hlyUb_ge] at hcast
    have hm1_div := div_le_div_of_nonneg_right hcast hs_pos.le
    rw [hleft_eq, hright_eq] at hdiv_y
    exact hm1_div.trans hdiv_y
  have hm2_le : 1 / ((A : ℝ) * Real.log (A : ℝ)) - 1 / ((A : ℝ) * (Real.log (A : ℝ)) ^ 2) ≤
      (m2 : ℝ) / (scale1T : ℝ) := by
    have hanti := sub_inv_sq_antitone h2_lALb hlA_lb
    have hdiv_A := div_le_div_of_nonneg_right hanti hA0.le
    have hright_eq : (1 / ((lALb : ℝ) / (scale1T : ℝ)) - 1 / ((lALb : ℝ) / (scale1T : ℝ)) ^ 2) / (A : ℝ) =
        ((scale1T : ℝ) * (scale1T : ℝ) * ((lALb : ℝ) - (scale1T : ℝ)) /
          ((A : ℝ) * (lALb : ℝ) * (lALb : ℝ))) / (scale1T : ℝ) := by
      field_simp [hs_pos.ne', hA0.ne', hlALb_pos.ne']
    have hleft_eq : (1 / Real.log (A : ℝ) - 1 / (Real.log (A : ℝ)) ^ 2) / (A : ℝ) =
        1 / ((A : ℝ) * Real.log (A : ℝ)) - 1 / ((A : ℝ) * (Real.log (A : ℝ)) ^ 2) := by
      ring
    have hden_pos : 0 < A * lALb * lALb := mul_pos (mul_pos hA_nat hlALb_nat) hlALb_nat
    have hcast := nat_le_ceilDiv_cast (scale1T * scale1T * (lALb - scale1T)) (A * lALb * lALb) hden_pos
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hlALb_ge] at hcast
    have hm2_div := div_le_div_of_nonneg_right hcast hs_pos.le
    rw [hleft_eq, hright_eq] at hdiv_A
    exact hdiv_A.trans hm2_div
  have hc34 : 2 * Real.sqrt (47 / 1000 : ℝ) ≤ (434 / 1000 : ℝ) := by
    have hsq : Real.sqrt (47 / 1000 : ℝ) ≤ (217 / 1000 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hc12_y : 2 * Real.sqrt (184 / 100 : ℝ) + (94 / 1000 : ℝ) ≤ (2807 / 1000 : ℝ) := by
    have hsq : Real.sqrt (184 / 100 : ℝ) ≤ (13565 / 10000 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hc12 : 2 * Real.sqrt (184 / 100 : ℝ) + (94 / 1000 : ℝ) + (739 / 100 : ℝ) ≤
      (10197 / 1000 : ℝ) := by linarith
  have hc0 : 2 * Real.sqrt 18 + (184 / 100 : ℝ) ≤ (10326 / 1000 : ℝ) := by
    have hsq : Real.sqrt 18 ≤ (4243 / 1000 : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hy14_pos : 0 < y14 := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hy_nat)
  have hy12_pos : 0 < y12 := Nat.sqrt_pos.mpr hy_nat
  have hA14_pos : 0 < A14 := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr hA_nat)
  have hA12_pos : 0 < A12 := Nat.sqrt_pos.mpr hA_nat
  have hy14_rne : (y14 : ℝ) ≠ 0 := by exact_mod_cast hy14_pos.ne'
  have hy12_rne : (y12 : ℝ) ≠ 0 := by exact_mod_cast hy12_pos.ne'
  have hA14_rne : (A14 : ℝ) ≠ 0 := by exact_mod_cast hA14_pos.ne'
  have hA12_rne : (A12 : ℝ) ≠ 0 := by exact_mod_cast hA12_pos.ne'
  have hy_54 := rpow_neg_five_fourths_le (by omega : 16 ≤ y)
  have hy_32 := rpow_neg_three_halves_le (by omega : 1 ≤ y)
  have hy_2 : (y : ℝ) ^ (-(2 : ℝ)) = ((y : ℝ) * (y : ℝ))⁻¹ := by
    rw [Real.rpow_neg hy0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
  have hA_54 := rpow_neg_five_fourths_le (by omega : 16 ≤ A)
  have hA_32 := rpow_neg_three_halves_le (by omega : 1 ≤ A)
  have hA_2 : (A : ℝ) ^ (-(2 : ℝ)) = ((A : ℝ) * (A : ℝ))⁻¹ := by
    rw [Real.rpow_neg hA0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
  have hef_le : (2 + 1 / Real.log (y : ℝ)) / Real.log (y : ℝ) ≤
      (scale1T : ℝ) * (numEf : ℝ) / (lyLb : ℝ) ^ 2 := by
    have h1 : (2 + 1 / Real.log (y : ℝ)) / Real.log (y : ℝ) ≤
        (2 + 1 / ((lyLb : ℝ) / (scale1T : ℝ))) / ((lyLb : ℝ) / (scale1T : ℝ)) := by
      gcongr
    refine h1.trans_eq ?_
    dsimp [numEf]
    push_cast
    field_simp [hs_pos.ne', hlyLb_pos.ne']
  have hlogy_inv : 1 / Real.log (y : ℝ) ≤ (scale1T : ℝ) / (lyLb : ℝ) := by
    rw [one_div]; exact inv_anti₀ (by positivity) hly_lb |>.trans_eq (by rw [inv_div])
  have hlogA_inv : 1 / Real.log (A : ℝ) ≤ (scale1T : ℝ) / (lALb : ℝ) := by
    rw [one_div]; exact inv_anti₀ (by positivity) hlA_lb |>.trans_eq (by rw [inv_div])
  have hbound : ∀ {val : ℝ} {n d : ℕ}, 0 < d →
      val ≤ ((n : ℝ) / (d : ℝ)) / (scale1T : ℝ) →
      val ≤ ((ceilDivNat n d : ℕ) : ℝ) / (scale1T : ℝ) := fun hd hv ↦
    hv.trans (div_le_div_of_nonneg_right (nat_le_ceilDiv_cast _ _ hd) hs_pos.le)
  have hie1 : ((2 + 1 / Real.log (y : ℝ)) / Real.log (y : ℝ)) *
      ((2 * Real.sqrt (47 / 1000 : ℝ)) * (4 / 5 : ℝ) * (y : ℝ) ^ (-(5 / 4 : ℝ))) ≤
      (ie1 : ℝ) / (scale1T : ℝ) := by
    refine hbound (mul_pos (mul_pos (mul_pos (mul_pos hlyLb_nat hlyLb_nat) (by norm_num)) hy_nat) hy14_pos) ?_
    have hmul1 : (2 * Real.sqrt (47 / 1000 : ℝ)) * (4 / 5 : ℝ) ≤ (434 / 1000 : ℝ) * (4 / 5 : ℝ) :=
      mul_le_mul_of_nonneg_right hc34 (by norm_num)
    have hmul2 : (2 * Real.sqrt (47 / 1000 : ℝ)) * (4 / 5 : ℝ) * (y : ℝ) ^ (-(5 / 4 : ℝ)) ≤
        ((434 / 1000 : ℝ) * (4 / 5 : ℝ)) * ((y : ℝ) * (y14 : ℝ))⁻¹ :=
      mul_le_mul hmul1 hy_54 (by positivity) (by positivity)
    have hstep := mul_le_mul hef_le hmul2 (by positivity) (by positivity)
    refine hstep.trans_eq ?_
    push_cast [y14]
    field_simp [hs_pos.ne', hlyLb_pos.ne', hy0.ne', hy14_rne]
    ring
  have hie2 : ((2 + 1 / Real.log (y : ℝ)) / Real.log (y : ℝ)) *
      ((2 * Real.sqrt (184 / 100 : ℝ) + 94 / 1000 + 739 / 100) * (2 / 3 : ℝ) *
        (y : ℝ) ^ (-(3 / 2 : ℝ))) ≤ (ie2 : ℝ) / (scale1T : ℝ) := by
    refine hbound (mul_pos (mul_pos (mul_pos (mul_pos hlyLb_nat hlyLb_nat) (by norm_num)) hy_nat) hy12_pos) ?_
    have hmul1 : (2 * Real.sqrt (184 / 100 : ℝ) + 94 / 1000 + 739 / 100) * (2 / 3 : ℝ) ≤
        (10197 / 1000 : ℝ) * (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_right hc12 (by norm_num)
    have hmul2 : (2 * Real.sqrt (184 / 100 : ℝ) + 94 / 1000 + 739 / 100) * (2 / 3 : ℝ) *
          (y : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        ((10197 / 1000 : ℝ) * (2 / 3 : ℝ)) * ((y : ℝ) * (y12 : ℝ))⁻¹ :=
      mul_le_mul hmul1 hy_32 (by positivity) (by positivity)
    have hstep := mul_le_mul hef_le hmul2 (by positivity) (by positivity)
    refine hstep.trans_eq ?_
    push_cast [y12]
    field_simp [hs_pos.ne', hlyLb_pos.ne', hy0.ne', hy12_rne]
    ring
  have hie3 : ((2 + 1 / Real.log (y : ℝ)) / Real.log (y : ℝ)) *
      ((2 * Real.sqrt 18 + 184 / 100) * (1 / 2 : ℝ) * (y : ℝ) ^ (-(2 : ℝ))) ≤
      (ie3 : ℝ) / (scale1T : ℝ) := by
    refine hbound (mul_pos (mul_pos (mul_pos (mul_pos hlyLb_nat hlyLb_nat) (by norm_num)) hy_nat) hy_nat) ?_
    have hmul1 : (2 * Real.sqrt 18 + 184 / 100) * (1 / 2 : ℝ) ≤ (10326 / 1000 : ℝ) * (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hc0 (by norm_num)
    have hmul2 : (2 * Real.sqrt 18 + 184 / 100) * (1 / 2 : ℝ) * (y : ℝ) ^ (-(2 : ℝ)) ≤
        ((10326 / 1000 : ℝ) * (1 / 2 : ℝ)) * ((y : ℝ) * (y : ℝ))⁻¹ :=
      mul_le_mul hmul1 hy_2.le (by positivity) (by positivity)
    have hstep := mul_le_mul hef_le hmul2 (by positivity) (by positivity)
    refine hstep.trans_eq ?_
    push_cast
    field_simp [hs_pos.ne', hlyLb_pos.ne', hy0.ne']
    ring
  have hbq1 : (2 * Real.sqrt (47 / 1000 : ℝ) * (A : ℝ) ^ (-(5 / 4 : ℝ))) / Real.log (A : ℝ) ≤
      (bq1 : ℝ) / (scale1T : ℝ) := by
    refine hbound (mul_pos (mul_pos (mul_pos hlALb_nat (by norm_num)) hA_nat) hA14_pos) ?_
    rw [div_eq_mul_one_div]
    have hmul1 : 2 * Real.sqrt (47 / 1000 : ℝ) * (A : ℝ) ^ (-(5 / 4 : ℝ)) ≤
        (434 / 1000 : ℝ) * ((A : ℝ) * (A14 : ℝ))⁻¹ :=
      mul_le_mul hc34 hA_54 (by positivity) (by positivity)
    have hstep := mul_le_mul hmul1 hlogA_inv (by positivity) (by positivity)
    refine hstep.trans_eq ?_
    push_cast [A14]
    field_simp [hs_pos.ne', hlALb_pos.ne', hA0.ne', hA14_rne]
  have hbq2 : ((2 * Real.sqrt (184 / 100 : ℝ) + 94 / 1000 + 739 / 100) *
      (A : ℝ) ^ (-(3 / 2 : ℝ))) / Real.log (A : ℝ) ≤ (bq2 : ℝ) / (scale1T : ℝ) := by
    refine hbound (mul_pos (mul_pos (mul_pos hlALb_nat (by norm_num)) hA_nat) hA12_pos) ?_
    rw [div_eq_mul_one_div]
    have hmul1 : (2 * Real.sqrt (184 / 100 : ℝ) + 94 / 1000 + 739 / 100) * (A : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        (10197 / 1000 : ℝ) * ((A : ℝ) * (A12 : ℝ))⁻¹ :=
      mul_le_mul hc12 hA_32 (by positivity) (by positivity)
    have hstep := mul_le_mul hmul1 hlogA_inv (by positivity) (by positivity)
    refine hstep.trans_eq ?_
    push_cast [A12]
    field_simp [hs_pos.ne', hlALb_pos.ne', hA0.ne', hA12_rne]
  have hbq3 : ((2 * Real.sqrt 18 + 184 / 100) * (A : ℝ) ^ (-(2 : ℝ))) / Real.log (A : ℝ) ≤
      (bq3 : ℝ) / (scale1T : ℝ) := by
    refine hbound (mul_pos (mul_pos (mul_pos hlALb_nat (by norm_num)) hA_nat) hA_nat) ?_
    rw [div_eq_mul_one_div]
    have hmul1 : (2 * Real.sqrt 18 + 184 / 100) * (A : ℝ) ^ (-(2 : ℝ)) ≤
        (10326 / 1000 : ℝ) * ((A : ℝ) * (A : ℝ))⁻¹ :=
      mul_le_mul hc0 hA_2.le (by positivity) (by positivity)
    have hstep := mul_le_mul hmul1 hlogA_inv (by positivity) (by positivity)
    refine hstep.trans_eq ?_
    push_cast
    field_simp [hs_pos.ne', hlALb_pos.ne', hA0.ne']
  have hby1 : (2 * Real.sqrt (47 / 1000 : ℝ) * (y : ℝ) ^ (-(5 / 4 : ℝ))) / Real.log (y : ℝ) ≤
      (by1 : ℝ) / (scale1T : ℝ) := by
    refine hbound (mul_pos (mul_pos (mul_pos hlyLb_nat (by norm_num)) hy_nat) hy14_pos) ?_
    rw [div_eq_mul_one_div]
    have hmul1 : 2 * Real.sqrt (47 / 1000 : ℝ) * (y : ℝ) ^ (-(5 / 4 : ℝ)) ≤
        (434 / 1000 : ℝ) * ((y : ℝ) * (y14 : ℝ))⁻¹ :=
      mul_le_mul hc34 hy_54 (by positivity) (by positivity)
    have hstep := mul_le_mul hmul1 hlogy_inv (by positivity) (by positivity)
    refine hstep.trans_eq ?_
    push_cast [y14]
    field_simp [hs_pos.ne', hlyLb_pos.ne', hy0.ne', hy14_rne]
  have hby2 : ((2 * Real.sqrt (184 / 100 : ℝ) + 94 / 1000) *
      (y : ℝ) ^ (-(3 / 2 : ℝ))) / Real.log (y : ℝ) ≤ (by2 : ℝ) / (scale1T : ℝ) := by
    refine hbound (mul_pos (mul_pos (mul_pos hlyLb_nat (by norm_num)) hy_nat) hy12_pos) ?_
    rw [div_eq_mul_one_div]
    have hmul1 : (2 * Real.sqrt (184 / 100 : ℝ) + 94 / 1000) * (y : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        (2807 / 1000 : ℝ) * ((y : ℝ) * (y12 : ℝ))⁻¹ :=
      mul_le_mul hc12_y hy_32 (by positivity) (by positivity)
    have hstep := mul_le_mul hmul1 hlogy_inv (by positivity) (by positivity)
    refine hstep.trans_eq ?_
    push_cast [y12]
    field_simp [hs_pos.ne', hlyLb_pos.ne', hy0.ne', hy12_rne]
  have hby3 : ((2 * Real.sqrt 18 + 184 / 100) * (y : ℝ) ^ (-(2 : ℝ))) / Real.log (y : ℝ) ≤
      (by3 : ℝ) / (scale1T : ℝ) := by
    refine hbound (mul_pos (mul_pos (mul_pos hlyLb_nat (by norm_num)) hy_nat) hy_nat) ?_
    rw [div_eq_mul_one_div]
    have hmul1 : (2 * Real.sqrt 18 + 184 / 100) * (y : ℝ) ^ (-(2 : ℝ)) ≤
        (10326 / 1000 : ℝ) * ((y : ℝ) * (y : ℝ))⁻¹ :=
      mul_le_mul hc0 hy_2.le (by positivity) (by positivity)
    have hstep := mul_le_mul hmul1 hlogy_inv (by positivity) (by positivity)
    refine hstep.trans_eq ?_
    push_cast
    field_simp [hs_pos.ne', hlyLb_pos.ne', hy0.ne']
  have hcast_eq : ((abelNatLB y A : ℕ) : ℝ) / (scale1T : ℝ) =
      (m1 : ℝ) / (scale1T : ℝ) - (sub : ℝ) / (scale1T : ℝ) := by
    have hnat : abelNatLB y A = m1 - sub := rfl
    rw [hnat, Nat.cast_sub hsub_le, sub_div]
  rw [hcast_eq]
  unfold abelS2LB
  dsimp only [sub]
  simp only [Nat.cast_add, add_div] at *
  have hid1 : ((2 + 1 / Real.log (y : ℝ)) / Real.log (y : ℝ)) *
      (2 * Real.sqrt (47 / 1000 : ℝ) * (4 / 5 : ℝ) * (y : ℝ) ^ (-(5 / 4 : ℝ)) +
        (2 * Real.sqrt (184 / 100 : ℝ) + 94 / 1000 + 739 / 100) * (2 / 3 : ℝ) *
          (y : ℝ) ^ (-(3 / 2 : ℝ)) +
        (2 * Real.sqrt 18 + 184 / 100) * (1 / 2 : ℝ) * (y : ℝ) ^ (-(2 : ℝ))) =
      ((2 + 1 / Real.log (y : ℝ)) / Real.log (y : ℝ)) *
        (2 * Real.sqrt (47 / 1000 : ℝ) * (4 / 5 : ℝ) * (y : ℝ) ^ (-(5 / 4 : ℝ))) +
      ((2 + 1 / Real.log (y : ℝ)) / Real.log (y : ℝ)) *
        ((2 * Real.sqrt (184 / 100 : ℝ) + 94 / 1000 + 739 / 100) * (2 / 3 : ℝ) *
          (y : ℝ) ^ (-(3 / 2 : ℝ))) +
      ((2 + 1 / Real.log (y : ℝ)) / Real.log (y : ℝ)) *
        ((2 * Real.sqrt 18 + 184 / 100) * (1 / 2 : ℝ) * (y : ℝ) ^ (-(2 : ℝ))) := by ring
  have hid2 : (2 * Real.sqrt (47 / 1000 : ℝ) * (A : ℝ) ^ (-(5 / 4 : ℝ)) +
      (2 * Real.sqrt (184 / 100 : ℝ) + 94 / 1000 + 739 / 100) * (A : ℝ) ^ (-(3 / 2 : ℝ)) +
      (2 * Real.sqrt 18 + 184 / 100) * (A : ℝ) ^ (-(2 : ℝ))) / Real.log (A : ℝ) =
      (2 * Real.sqrt (47 / 1000 : ℝ) * (A : ℝ) ^ (-(5 / 4 : ℝ))) / Real.log (A : ℝ) +
      ((2 * Real.sqrt (184 / 100 : ℝ) + 94 / 1000 + 739 / 100) * (A : ℝ) ^ (-(3 / 2 : ℝ))) /
        Real.log (A : ℝ) +
      ((2 * Real.sqrt 18 + 184 / 100) * (A : ℝ) ^ (-(2 : ℝ))) / Real.log (A : ℝ) := by ring
  have hid3 : (2 * Real.sqrt (47 / 1000 : ℝ) * (y : ℝ) ^ (-(5 / 4 : ℝ)) +
      (2 * Real.sqrt (184 / 100 : ℝ) + 94 / 1000) * (y : ℝ) ^ (-(3 / 2 : ℝ)) +
      (2 * Real.sqrt 18 + 184 / 100) * (y : ℝ) ^ (-(2 : ℝ))) / Real.log (y : ℝ) =
      (2 * Real.sqrt (47 / 1000 : ℝ) * (y : ℝ) ^ (-(5 / 4 : ℝ))) / Real.log (y : ℝ) +
      ((2 * Real.sqrt (184 / 100 : ℝ) + 94 / 1000) * (y : ℝ) ^ (-(3 / 2 : ℝ))) /
        Real.log (y : ℝ) +
      ((2 * Real.sqrt 18 + 184 / 100) * (y : ℝ) ^ (-(2 : ℝ))) / Real.log (y : ℝ) := by ring
  linarith [hid1, hid2, hid3, hm1_le, hm2_le, hie1, hie2, hie3, hbq1, hbq2, hbq3, hby1, hby2, hby3]

/-! ### 4. Regime 2 Interval Verifier and Soundness -/

@[expose] def reg2K2 (B : ℕ) : ℕ :=
  ceilDivNat (ceilSqrt (2 * (bpUbNat B + 1))) 50

@[expose] def reg2Y2 (B : ℕ) : ℕ :=
  50 * reg2K2 B

@[expose] def reg2Y3 (B : ℕ) : ℕ :=
  ceilCbrt (3 * (bpUbNat B + 1))

@[expose] def reg2E2 (tbl : List Table50Entry) (B : ℕ) : Table50Entry :=
  tbl.getD (440 - reg2K2 B) (0, 0, 0)

@[expose] def reg2EA (tbl : List Table50Entry) (A : ℕ) : Table50Entry :=
  tbl.getD (440 - Nat.sqrt A / 50) (0, 0, 0)

@[expose] def reg2D1T (tbl : List Table50Entry) (A B : ℕ) : ℕ :=
  ((reg2E2 tbl B).2.1 - (reg2EA tbl A).1) +
    reg2Y3 B * (4 * scale1T + logFracUb1T (logNatUb1T (bpUbNat B) 5) scale1T 5) +
    ceilDivNat (psiErr1000Ub B * scale1T) 1000

@[expose] def reg2MinLb (A B : ℕ) : ℕ :=
  A - ceilDivNat (psiErr1000Ub B) 1000

@[expose] def reg2Concav1T (tbl : List Table50Entry) (A B : ℕ) : ℕ :=
  ceilDivNat
    (reg2D1T tbl A B * reg2D1T tbl A B * (logNatUb1T (reg2MinLb A B) 5 + scale1T))
    (2 * reg2MinLb A B * reg2MinLb A B * logNatLb1T (reg2MinLb A B) 5 *
      logNatLb1T (reg2MinLb A B) 5)

@[expose] def reg2S2 (tbl : List Table50Entry) (A B : ℕ) : ℕ :=
  max (s2Lb100kVal - (reg2E2 tbl B).2.2) (abelNatLB (reg2Y2 B) A)

@[expose] def reg2Rhs1T (tbl : List Table50Entry) (A B : ℕ) : ℕ :=
  ((3 * (reg2Y2 B - 1) - 2) * reg2S2 tbl A B) / (6 * (reg2Y2 B - 1))

def checkReg2Interval (tbl : List Table50Entry) (A B : ℕ) : Bool :=
  decide (bpUbNat B + 1 ≤ 2 * A) &&
  decide (reg2K2 B ≤ 440) &&
  decide ((reg2EA tbl A).1 ≤ (reg2E2 tbl B).2.1) &&
  decide (scale1T ≤ logNatUb1T (bpUbNat B) 5) &&
  decide (reg2Y3 B * reg2Y3 B ≤ A) &&
  decide (ceilDivNat (psiErr1000Ub B) 1000 + 100 ≤ A) &&
  decide (100 ≤ reg2Y2 B) &&
  decide (reg2Y2 B ≤ A) &&
  decide (reg2Concav1T tbl A B + mertensPsiTailUBNat1T A < reg2Rhs1T tbl A B)

private lemma reg2_concav_le {A B d1T : ℕ} {q : ℝ} {N : ℕ}
    (herr_A : ceilDivNat (psiErr1000Ub B) 1000 + 100 ≤ A)
    (hAq : (A : ℝ) ≤ q) (hqB : q ≤ (B : ℝ))
    (hpsi_q : |Chebyshev.psi q - q| ≤ psiErrRH q)
    (hlogN_ge_psi : Chebyshev.psi q ≤ Real.log (N : ℝ))
    (hdelta : |Real.log (N : ℝ) - q| ≤ (d1T : ℝ) / (scale1T : ℝ)) :
    (1 / 2 : ℝ) * (Real.log (N : ℝ) - q) ^ 2 * mertensWeight (min q (Real.log (N : ℝ))) ≤
      ((ceilDivNat (d1T * d1T * (logNatUb1T (A - ceilDivNat (psiErr1000Ub B) 1000) 5 + scale1T))
        (2 * (A - ceilDivNat (psiErr1000Ub B) 1000) * (A - ceilDivNat (psiErr1000Ub B) 1000) *
          logNatLb1T (A - ceilDivNat (psiErr1000Ub B) 1000) 5 *
          logNatLb1T (A - ceilDivNat (psiErr1000Ub B) 1000) 5) : ℕ) : ℝ) / (scale1T : ℝ) := by
  set errB := ceilDivNat (psiErr1000Ub B) 1000
  set minLb := A - errB
  set lminLb := logNatLb1T minLb 5
  set lminUb := logNatUb1T minLb 5
  have hs_pos : (0 : ℝ) < (scale1T : ℝ) := by norm_num [scale1T]
  have hminLb_100 : 100 ≤ minLb := by dsimp [minLb]; omega
  have hminLb_nat : 0 < minLb := by omega
  have hminLb_pos : (0 : ℝ) < (minLb : ℝ) := by exact_mod_cast hminLb_nat
  have hminLb_r1 : (1 : ℝ) < (minLb : ℝ) := by exact_mod_cast (by omega : 1 < minLb)
  have hlmin_2T : 2 * scale1T ≤ lminLb := logNatLb1T_ge_2T hminLb_100
  have hlminLb_nat : 0 < lminLb := by unfold scale1T at hlmin_2T; omega
  have hlminLb_pos : (0 : ℝ) < (lminLb : ℝ) := by exact_mod_cast hlminLb_nat
  have herr_B_r : psiErrRH (B : ℝ) ≤ (errB : ℝ) :=
    (psiErrRH_le_nat B).trans (nat_le_ceilDiv_cast (psiErr1000Ub B) 1000 (by norm_num))
  have hq0 : 0 ≤ q := by linarith
  have hpsi_err_q : psiErrRH q ≤ psiErrRH (B : ℝ) := psiErrRH_mono hq0 hqB
  have hminLb_le_q : (minLb : ℝ) ≤ q := by
    have heq : ((A - errB : ℕ) : ℝ) = (A : ℝ) - (errB : ℝ) := Nat.cast_sub (by omega)
    have h0 : (0 : ℝ) ≤ (errB : ℝ) := Nat.cast_nonneg errB
    dsimp [minLb]; rw [heq]; linarith
  have hminLb_le_logN : (minLb : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 := (abs_le.mp hpsi_q).1
    have heq : ((A - errB : ℕ) : ℝ) = (A : ℝ) - (errB : ℝ) := Nat.cast_sub (by omega)
    dsimp [minLb]; rw [heq]; linarith
  have hmin_ge : (minLb : ℝ) ≤ min q (Real.log (N : ℝ)) := le_min hminLb_le_q hminLb_le_logN
  have hmw_le : mertensWeight (min q (Real.log (N : ℝ))) ≤ mertensWeight (minLb : ℝ) :=
    mertensWeight_antitone hminLb_r1 hmin_ge
  have hmw_nat : mertensWeight (minLb : ℝ) ≤
      (scale1T : ℝ) * ((lminUb : ℝ) + (scale1T : ℝ)) / ((minLb : ℝ) ^ 2 * (lminLb : ℝ) ^ 2) := by
    have hl_lb : (lminLb : ℝ) / (scale1T : ℝ) ≤ Real.log (minLb : ℝ) :=
      logNatLb1T_le (by omega)
    have hl_ub : Real.log (minLb : ℝ) ≤ (lminUb : ℝ) / (scale1T : ℝ) :=
      le_logNatUb1T (by omega) (by norm_num)
    unfold mertensWeight
    have hnum : Real.log (minLb : ℝ) + 1 ≤ ((lminUb : ℝ) + (scale1T : ℝ)) / (scale1T : ℝ) := by
      rw [add_div, div_self hs_pos.ne']; linarith
    have hden : ((minLb : ℝ) ^ 2 * (lminLb : ℝ) ^ 2) / (scale1T : ℝ) ^ 2 ≤
        (minLb : ℝ) ^ 2 * (Real.log (minLb : ℝ)) ^ 2 := by
      have hsq : ((lminLb : ℝ) / (scale1T : ℝ)) ^ 2 ≤ (Real.log (minLb : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hl_lb 2
      rw [div_pow] at hsq
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq (by
      field_simp [hs_pos.ne', hminLb_pos.ne', hlminLb_pos.ne'])
  have hsq : (Real.log (N : ℝ) - q) ^ 2 ≤ ((d1T : ℝ) / (scale1T : ℝ)) ^ 2 := by
    rw [← sq_abs (Real.log (N : ℝ) - q)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdelta 2
  have hm1 := mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (hmw_le.trans hmw_nat) (mertensWeight_pos (hminLb_r1.trans_le hmin_ge)).le (by positivity)
  have hden_pos : 0 < 2 * minLb * minLb * lminLb * lminLb :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hminLb_nat) hminLb_nat) hlminLb_nat) hlminLb_nat
  have hceil := nat_le_ceilDiv_cast (d1T * d1T * (lminUb + scale1T))
    (2 * minLb * minLb * lminLb * lminLb) hden_pos
  refine hm1.trans ?_
  rw [le_div_iff₀ hs_pos]
  push_cast at hceil
  have heq : (1 / 2 : ℝ) * ((d1T : ℝ) / (scale1T : ℝ)) ^ 2 *
      ((scale1T : ℝ) * ((lminUb : ℝ) + (scale1T : ℝ)) /
        ((minLb : ℝ) ^ 2 * (lminLb : ℝ) ^ 2)) * (scale1T : ℝ) =
      (d1T : ℝ) * (d1T : ℝ) * ((lminUb : ℝ) + (scale1T : ℝ)) /
        (2 * (minLb : ℝ) * (minLb : ℝ) * (lminLb : ℝ) * (lminLb : ℝ)) := by
    field_simp [hs_pos.ne']
  rw [heq]
  exact hceil

private lemma reg2_s2_le (hRH : RiemannHypothesis) {A q Y2 e2s2 : ℕ}
    (h100_Y2 : 100 ≤ Y2) (hY2_A : Y2 ≤ A) (hAq : A ≤ q)
    (hq_100k : 100000 ≤ q)
    (hs2_pos : 0 < max (s2Lb100kVal - e2s2) (abelNatLB Y2 A))
    (he2 : ∑ p ∈ Nat.primesLE Y2, 1 / (p : ℝ) ^ 2 ≤ (e2s2 : ℝ) / (scale1T : ℝ)) :
    ((max (s2Lb100kVal - e2s2) (abelNatLB Y2 A) : ℕ) : ℝ) / (scale1T : ℝ) ≤
      ∑ p ∈ (Nat.primesLE q).filter (fun p : ℕ ↦ (Y2 : ℝ) < (p : ℝ)), 1 / (p : ℝ) ^ 2 := by
  have hs_pos : (0 : ℝ) < (scale1T : ℝ) := by norm_num [scale1T]
  rcases le_total (abelNatLB Y2 A) (s2Lb100kVal - e2s2) with hle | hge
  · rw [max_eq_left hle]
    have he2_lt : e2s2 ≤ s2Lb100kVal := by
      have : 0 < s2Lb100kVal - e2s2 := by omega
      omega
    have hY2_100k : Y2 ≤ 100000 := by
      by_contra! hgt
      have hsub100k : Nat.primesLE 100000 ⊆ Nat.primesLE Y2 := by
        intro p hp
        simp only [Nat.mem_primesLE] at hp ⊢
        exact ⟨by omega, hp.2⟩
      have hsum_le : ∑ p ∈ Nat.primesLE 100000, 1 / (p : ℝ) ^ 2 ≤
          ∑ p ∈ Nat.primesLE Y2, 1 / (p : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub100k fun _ _ _ ↦ by positivity
      have hval_le : (s2Lb100kVal : ℝ) / (scale1T : ℝ) ≤ (e2s2 : ℝ) / (scale1T : ℝ) :=
        s2Lb100k_le.trans (hsum_le.trans he2)
      have hnat_le : s2Lb100kVal ≤ e2s2 := by
        rw [div_le_div_iff_of_pos_right hs_pos] at hval_le
        exact_mod_cast hval_le
      omega
    have hsplit100k : ∑ p ∈ Nat.primesLE 100000, 1 / (p : ℝ) ^ 2 =
        ∑ p ∈ Nat.primesLE Y2, 1 / (p : ℝ) ^ 2 +
          ∑ p ∈ (Nat.primesLE 100000).filter (fun p : ℕ ↦ (Y2 : ℝ) < (p : ℝ)), 1 / (p : ℝ) ^ 2 := by
      have hflt : (Nat.primesLE 100000).filter (fun p : ℕ ↦ (p : ℝ) ≤ (Y2 : ℝ)) = Nat.primesLE Y2 := by
        ext p
        simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.cast_le]
        constructor
        · rintro ⟨⟨_, hp⟩, hpy⟩; exact ⟨hpy, hp⟩
        · rintro ⟨hpy, hp⟩; exact ⟨⟨hpy.trans hY2_100k, hp⟩, hpy⟩
      have hflt_not : (Nat.primesLE 100000).filter (fun p : ℕ ↦ ¬ (p : ℝ) ≤ (Y2 : ℝ)) =
          (Nat.primesLE 100000).filter (fun p : ℕ ↦ (Y2 : ℝ) < (p : ℝ)) := by
        congr 1; ext p; simp [not_le]
      rw [← Finset.sum_filter_add_sum_filter_not (Nat.primesLE 100000) (fun p : ℕ ↦ (p : ℝ) ≤ (Y2 : ℝ)),
        hflt, hflt_not]
    have hsub_q : (Nat.primesLE 100000).filter (fun p : ℕ ↦ (Y2 : ℝ) < (p : ℝ)) ⊆
        (Nat.primesLE q).filter (fun p : ℕ ↦ (Y2 : ℝ) < (p : ℝ)) := by
      intro p hp
      simp only [Finset.mem_filter, Nat.mem_primesLE] at hp ⊢
      exact ⟨⟨hp.1.1.trans hq_100k, hp.1.2⟩, hp.2⟩
    have hsum_mono :
        ∑ p ∈ (Nat.primesLE 100000).filter (fun p : ℕ ↦ (Y2 : ℝ) < (p : ℝ)), 1 / (p : ℝ) ^ 2 ≤
        ∑ p ∈ (Nat.primesLE q).filter (fun p : ℕ ↦ (Y2 : ℝ) < (p : ℝ)), 1 / (p : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_q fun _ _ _ ↦ by positivity
    rw [Nat.cast_sub he2_lt, sub_div]
    linarith [s2Lb100k_le, he2]
  · rw [max_eq_right hge]
    have hs2_ab : 0 < abelNatLB Y2 A := by omega
    have h1 := abelNatLB_le h100_Y2 hY2_A hs2_ab
    have h2 := abelS2LB_mono_right (y := (Y2 : ℝ)) (q₁ := (A : ℝ)) (q₂ := (q : ℝ))
      (show (100 : ℝ) ≤ (Y2 : ℝ) by exact_mod_cast h100_Y2)
      (by exact_mod_cast hY2_A) (by exact_mod_cast hAq)
    have h3 := abelS2LB_le_sum_Ioc_inv_sq_of_rh hRH (y := (Y2 : ℝ)) (q := (q : ℝ))
      (show (100 : ℝ) ≤ (Y2 : ℝ) by exact_mod_cast h100_Y2)
      (by exact_mod_cast (hY2_A.trans hAq))
    simpa only [Nat.floor_natCast] using h1.trans (h2.trans h3)

private lemma checkReg2Interval_sound (hRH : RiemannHypothesis) {tbl : List Table50Entry}
    (htbl : ∀ k : ℕ, k ≤ 440 →
      let e := tbl.getD (440 - k) (0, 0, 0)
      (e.1 : ℝ) / (scale1T : ℝ) ≤ Chebyshev.theta ((50 * k : ℕ) : ℝ) ∧
      Chebyshev.theta ((50 * k : ℕ) : ℝ) ≤ (e.2.1 : ℝ) / (scale1T : ℝ) ∧
      ∑ p ∈ Nat.primesLE (50 * k), 1 / (p : ℝ) ^ 2 ≤ (e.2.2 : ℝ) / (scale1T : ℝ))
    {A B : ℕ} (hA100k : 100000 ≤ A) (_hAB : A ≤ B) (_hB_2e8 : B ≤ 200000000)
    (hok : checkReg2Interval tbl A B = true) :
    ∀ N : ℕ, N.IsColossallyAbundant → 720720 ≤ N →
      A ≤ N.greatestPrimeFactor → N.greatestPrimeFactor ≤ B →
      N.robinQuotient < Real.exp Real.eulerMascheroniConstant := by
  intro N hca hN hAq hqB
  unfold checkReg2Interval at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨hBp_2A, hk2_440⟩, he_ord⟩, hlBp_ge⟩, hY3_sq⟩, herr_A⟩, h100_Y2⟩, hY2_A⟩, hmain_lt⟩
  set q := N.greatestPrimeFactor
  have hs_pos : (0 : ℝ) < (scale1T : ℝ) := by norm_num [scale1T]
  have hs_nat : 0 < scale1T := scale1T_pos
  have hN2 : 2 ≤ N := by omega
  have hq_100k : 100000 ≤ q := hA100k.trans hAq
  have hB_10k : 10000 ≤ B := by omega
  have hq'_Bp : Nat.nextPrime q ≤ bpUbNat B := by
    exact_mod_cast ((by exact_mod_cast (nextPrime_mono hqB) :
      (Nat.nextPrime q : ℝ) ≤ (Nat.nextPrime B : ℝ)).trans (nextPrime_le_bpUbNat hRH hB_10k))
  have hq_lt_Bp : q < bpUbNat B := (Nat.lt_nextPrime q).trans_le hq'_Bp
  have hY2_csq : ceilSqrt (2 * (bpUbNat B + 1)) ≤ reg2Y2 B := by
    have h1 := nat_le_ceilDiv_cast (ceilSqrt (2 * (bpUbNat B + 1))) 50 (by norm_num)
    have h2 : (ceilSqrt (2 * (bpUbNat B + 1)) : ℝ) ≤ (reg2Y2 B : ℝ) := by
      dsimp only [reg2Y2, reg2K2]
      push_cast at h1 ⊢
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 50)] at h1
      linarith
    exact_mod_cast h2
  have hY2_lb : Real.sqrt (2 * ((Nat.nextPrime q : ℝ) + 1)) ≤ (reg2Y2 B : ℝ) := by
    have h1 : Real.sqrt (2 * ((Nat.nextPrime q : ℝ) + 1)) ≤
        Real.sqrt ((2 * (bpUbNat B + 1) : ℕ) : ℝ) := by
      refine Real.sqrt_le_sqrt ?_
      exact_mod_cast (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hq'_Bp 1))
    exact h1.trans ((sqrt_le_ceilSqrt (2 * (bpUbNat B + 1))).trans (by exact_mod_cast hY2_csq))
  have hY2_sharp_lb : Real.sqrt (2 * ((bpUbNat B : ℝ) + 1)) ≤ (reg2Y2 B : ℝ) := by
    have h1 : 2 * ((bpUbNat B : ℝ) + 1) = ((2 * (bpUbNat B + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [h1]
    exact (sqrt_le_ceilSqrt (2 * (bpUbNat B + 1))).trans (by exact_mod_cast hY2_csq)
  have hkA_440 : Nat.sqrt A / 50 ≤ 440 := by
    have hsq_le : Nat.sqrt A ≤ 20000 :=
      (Nat.sqrt_le_sqrt (by omega : A ≤ 20000 * 20000)).trans_eq (Nat.sqrt_eq 20000)
    omega
  have hY3_lb : (3 * ((bpUbNat B : ℝ) + 1)) ^ ((1 : ℝ) / 3) ≤ (reg2Y3 B : ℝ) := by
    have h1 : 3 * ((bpUbNat B : ℝ) + 1) = ((3 * (bpUbNat B + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [h1]
    exact rpow_one_third_le_ceilCbrt (3 * (bpUbNat B + 1))
  have hY3_sqA : (reg2Y3 B : ℝ) ≤ Real.sqrt (A : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (by simpa [sq] using hY3_sq))
  have hq'_2q : (Nat.nextPrime q : ℝ) + 1 ≤ 2 * (q : ℝ) := by
    exact_mod_cast ((Nat.add_le_add_right hq'_Bp 1).trans (hBp_2A.trans (Nat.mul_le_mul_left 2 hAq)))
  have hlog_sub_psi := ca_log_sub_psi_le_sharp hca hN (A := (A : ℝ)) (Bp := (bpUbNat B : ℝ))
    (Y2HI := (reg2Y2 B : ℝ)) (Y3HI := (reg2Y3 B : ℝ)) (by exact_mod_cast hA100k)
    (by exact_mod_cast hAq) (by exact_mod_cast hq'_Bp) hY2_sharp_lb hY3_lb hY3_sqA hq'_2q
  have he2_spec := htbl (reg2K2 B) hk2_440
  have heA_spec := htbl (Nat.sqrt A / 50) hkA_440
  rw [show 50 * reg2K2 B = reg2Y2 B from rfl] at he2_spec
  have htheta_sqA : Chebyshev.theta ((50 * (Nat.sqrt A / 50) : ℕ) : ℝ) ≤
      Chebyshev.theta (Real.sqrt (A : ℝ)) := by
    refine Chebyshev.theta_mono (Real.le_sqrt_of_sq_le ?_)
    have h50 : 50 * (Nat.sqrt A / 50) ≤ Nat.sqrt A := Nat.mul_div_le (Nat.sqrt A) 50
    have hsq_a : (50 * (Nat.sqrt A / 50)) * (50 * (Nat.sqrt A / 50)) ≤ A :=
      (Nat.mul_le_mul h50 h50).trans (Nat.sqrt_le A)
    exact_mod_cast (by simpa [sq] using hsq_a)
  have htheta_diff : Chebyshev.theta (reg2Y2 B : ℝ) - Chebyshev.theta (Real.sqrt (A : ℝ)) ≤
      (((reg2E2 tbl B).2.1 - (reg2EA tbl A).1 : ℕ) : ℝ) / (scale1T : ℝ) := by
    dsimp only [reg2E2, reg2EA]
    have h1 := he2_spec.2.1
    have h2 : ((tbl.getD (440 - Nat.sqrt A / 50) (0, 0, 0)).1 : ℝ) / (scale1T : ℝ) ≤
        Chebyshev.theta (Real.sqrt (A : ℝ)) :=
      heA_spec.1.trans htheta_sqA
    rw [Nat.cast_sub (by simpa [reg2E2, reg2EA] using he_ord), sub_div]
    linarith
  have hBp_pos : 0 < bpUbNat B := Nat.lt_of_le_of_lt (Nat.zero_le q) hq_lt_Bp
  have hlBp_ub : Real.log (bpUbNat B : ℝ) ≤ ((logNatUb1T (bpUbNat B) 5 : ℕ) : ℝ) / (scale1T : ℝ) :=
    le_logNatUb1T hBp_pos (by norm_num)
  have hlBp_ge1 : (1 : ℝ) ≤ Real.log (bpUbNat B : ℝ) := by
    have h14_nat : 14 ≤ bpUbNat B := ((by decide : 14 ≤ 100000).trans hq_100k).trans hq_lt_Bp.le
    have h14 : (14 : ℝ) ≤ (bpUbNat B : ℝ) := by exact_mod_cast h14_nat
    have he1 : Real.exp 1 < 14 := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by exact_mod_cast hBp_pos)).mpr (he1.le.trans h14)
  have hllBp_ub : Real.log (Real.log (bpUbNat B : ℝ)) ≤
      ((logFracUb1T (logNatUb1T (bpUbNat B) 5) scale1T 5 : ℕ) : ℝ) / (scale1T : ℝ) :=
    (Real.log_le_log (by linarith) hlBp_ub).trans (le_logFracUb1T hs_nat hlBp_ge (by norm_num))
  have hY3_log : (reg2Y3 B : ℝ) * (4 + Real.log (Real.log (bpUbNat B : ℝ))) ≤
      ((reg2Y3 B * (4 * scale1T + logFracUb1T (logNatUb1T (bpUbNat B) 5) scale1T 5) : ℕ) : ℝ) /
        (scale1T : ℝ) := by
    have h0 : 4 + Real.log (Real.log (bpUbNat B : ℝ)) ≤
        ((4 * scale1T + logFracUb1T (logNatUb1T (bpUbNat B) 5) scale1T 5 : ℕ) : ℝ) / (scale1T : ℝ) := by
      push_cast
      rw [add_div, mul_div_cancel_right₀ _ hs_pos.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg (reg2Y3 B))
    refine hmul.trans_eq ?_
    push_cast
    ring
  have hpsi_err_q : psiErrRH (q : ℝ) ≤ psiErrRH (B : ℝ) :=
    psiErrRH_mono (by positivity) (by exact_mod_cast hqB)
  have hpsi_err_1T : psiErrRH (q : ℝ) ≤
      ((ceilDivNat (psiErr1000Ub B * scale1T) 1000 : ℕ) : ℝ) / (scale1T : ℝ) := by
    have h1 := hpsi_err_q.trans (psiErrRH_le_nat B)
    have h2 := nat_le_ceilDiv_cast (psiErr1000Ub B * scale1T) 1000 (by norm_num)
    refine h1.trans ?_
    rw [le_div_iff₀ hs_pos]
    push_cast at h2
    linarith
  have hpsi_q := abs_psi_sub_id_le_psiErrRH hRH (show (100 : ℝ) ≤ (q : ℝ) by exact_mod_cast (by omega : 100 ≤ q))
  have hlogN_ge_psi : Chebyshev.psi (q : ℝ) ≤ Real.log (N : ℝ) := psi_le_log_of_ca hca hN2
  have hdelta_abs : |Real.log (N : ℝ) - (q : ℝ)| ≤ (reg2D1T tbl A B : ℝ) / (scale1T : ℝ) := by
    have hsplit : Real.log (N : ℝ) - (q : ℝ) =
        (Real.log (N : ℝ) - Chebyshev.psi (q : ℝ)) + (Chebyshev.psi (q : ℝ) - (q : ℝ)) := by ring
    rw [hsplit]
    have habs_sub1 : |Real.log (N : ℝ) - Chebyshev.psi (q : ℝ)| = Real.log (N : ℝ) - Chebyshev.psi (q : ℝ) :=
      abs_of_nonneg (sub_nonneg.mpr hlogN_ge_psi)
    have htri := abs_add_le (Real.log (N : ℝ) - Chebyshev.psi (q : ℝ)) (Chebyshev.psi (q : ℝ) - (q : ℝ))
    rw [habs_sub1] at htri
    have hpsi_abs : |Chebyshev.psi (q : ℝ) - (q : ℝ)| ≤
        ((ceilDivNat (psiErr1000Ub B * scale1T) 1000 : ℕ) : ℝ) / (scale1T : ℝ) :=
      hpsi_q.trans hpsi_err_1T
    dsimp only [reg2D1T]
    rw [Nat.cast_add, Nat.cast_add, add_div, add_div]
    linarith
  have hconcav_le : (1 / 2 : ℝ) * (Real.log (N : ℝ) - q) ^ 2 * mertensWeight (min q (Real.log (N : ℝ))) ≤
      (reg2Concav1T tbl A B : ℝ) / (scale1T : ℝ) := by
    dsimp only [reg2Concav1T, reg2MinLb]
    exact reg2_concav_le herr_A (by exact_mod_cast hAq) (by exact_mod_cast hqB) hpsi_q hlogN_ge_psi hdelta_abs
  have htail_le : mertensPsiTailUB (q : ℝ) ≤ (mertensPsiTailUBNat1T A : ℝ) / (scale1T : ℝ) :=
    (mertensPsiTailUB_antitone (by exact_mod_cast (by omega : 100 ≤ A))
      (by exact_mod_cast hAq)).trans (mertensPsiTailUB_le_nat (by omega))
  have hrhs_pos : 0 < reg2Rhs1T tbl A B := Nat.lt_of_le_of_lt (Nat.zero_le _) hmain_lt
  have hs2_pos : 0 < reg2S2 tbl A B := by
    by_contra! h0
    have h0' : reg2S2 tbl A B = 0 := Nat.eq_zero_of_le_zero h0
    dsimp only [reg2Rhs1T] at hrhs_pos
    rw [h0'] at hrhs_pos
    simp at hrhs_pos
  have hs2_le_sum : (reg2S2 tbl A B : ℝ) / (scale1T : ℝ) ≤
      ∑ p ∈ (Nat.primesLE q).filter (fun p : ℕ ↦ (reg2Y2 B : ℝ) < (p : ℝ)), 1 / (p : ℝ) ^ 2 := by
    dsimp only [reg2S2, reg2E2]
    exact reg2_s2_le hRH h100_Y2 hY2_A hAq hq_100k (by simpa [reg2S2, reg2E2] using hs2_pos) he2_spec.2.2
  have hY2_sub1 : 1 ≤ reg2Y2 B := (by decide : 1 ≤ 100).trans h100_Y2
  have hY2_gt1 : 0 < reg2Y2 B - 1 :=
    Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 100) h100_Y2)
  have hY2_sub1_r : ((reg2Y2 B - 1 : ℕ) : ℝ) = (reg2Y2 B : ℝ) - 1 := by
    rw [Nat.cast_sub hY2_sub1, Nat.cast_one]
  have hfac_eq : 1 / 2 - 1 / (3 * ((reg2Y2 B : ℝ) - 1)) =
      ((3 * (reg2Y2 B - 1) - 2 : ℕ) : ℝ) / (6 * (reg2Y2 B - 1 : ℕ) : ℝ) := by
    have h3 : 2 ≤ 3 * (reg2Y2 B - 1) :=
      Nat.le_trans (by decide : 2 ≤ 3 * 1) (Nat.mul_le_mul_left 3 hY2_gt1)
    rw [Nat.cast_sub h3]
    push_cast
    rw [hY2_sub1_r]
    have hden_ne : (reg2Y2 B : ℝ) - 1 ≠ 0 := by
      have : (100 : ℝ) ≤ (reg2Y2 B : ℝ) := by exact_mod_cast h100_Y2
      linarith
    field_simp [hden_ne]
    ring
  have hfac_nn : 0 ≤ ((3 * (reg2Y2 B - 1) - 2 : ℕ) : ℝ) / (6 * (reg2Y2 B - 1 : ℕ) : ℝ) := by
    positivity
  have hrhs_le : (reg2Rhs1T tbl A B : ℝ) / (scale1T : ℝ) ≤
      (1 / 2 - 1 / (3 * ((reg2Y2 B : ℝ) - 1))) *
        ∑ p ∈ (Nat.primesLE q).filter (fun p : ℕ ↦ (reg2Y2 B : ℝ) < (p : ℝ)), 1 / (p : ℝ) ^ 2 := by
    have hden_pos : 0 < 6 * (reg2Y2 B - 1) := mul_pos (by decide) hY2_gt1
    have hdiv := nat_div_cast_le ((3 * (reg2Y2 B - 1) - 2) * reg2S2 tbl A B) (6 * (reg2Y2 B - 1)) hden_pos
    have hdiv_r : (reg2Rhs1T tbl A B : ℝ) / (scale1T : ℝ) ≤
        ((3 * (reg2Y2 B - 1) - 2 : ℕ) : ℝ) / (6 * ((reg2Y2 B - 1 : ℕ) : ℝ)) *
          ((reg2S2 tbl A B : ℝ) / (scale1T : ℝ)) := by
      dsimp only [reg2Rhs1T]
      rw [div_mul_div_comm, div_le_div_iff₀ hs_pos (by positivity)]
      rw [le_div_iff₀ (by positivity)] at hdiv
      have hdiv' : ((reg2Rhs1T tbl A B : ℝ) * ((6 * (reg2Y2 B - 1) : ℕ) : ℝ)) * (scale1T : ℝ) ≤
          (((3 * (reg2Y2 B - 1) - 2 : ℕ) : ℝ) * (reg2S2 tbl A B : ℝ)) * (scale1T : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hs_pos.le
        simpa [Nat.cast_mul, reg2Rhs1T] using hdiv
      simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, reg2Rhs1T] using hdiv'
    rw [hfac_eq]
    exact hdiv_r.trans (mul_le_mul_of_nonneg_left hs2_le_sum hfac_nn)
  have hgap_r : ((reg2Concav1T tbl A B + mertensPsiTailUBNat1T A : ℕ) : ℝ) / (scale1T : ℝ) <
      (reg2Rhs1T tbl A B : ℝ) / (scale1T : ℝ) :=
    div_lt_div_of_pos_right (by exact_mod_cast hmain_lt) hs_pos
  rw [Nat.cast_add, add_div] at hgap_r
  have hmargin :
      (1 / 2 : ℝ) * (Real.log (N : ℝ) - (q : ℝ)) ^ 2 * mertensWeight (min (q : ℝ) (Real.log (N : ℝ))) +
          mertensPsiTailUB (q : ℝ) <
        (1 / 2 - 1 / (3 * ((reg2Y2 B : ℝ) - 1))) *
          ∑ p ∈ (Nat.primesLE q).filter (fun p : ℕ ↦ (reg2Y2 B : ℝ) < (p : ℝ)), 1 / (p : ℝ) ^ 2 := by
    linarith
  dsimp only [q] at hmargin
  exact ca_robinQuotient_lt_exp_gamma_of_margin hRH hca hN hq_100k hY2_lb
    (by exact_mod_cast hY2_A.trans hAq) hmargin

def checkReg2Loop (tbl : List Table50Entry) : ℕ → ℕ → Bool
  | 0, A => decide (200000000 ≤ A)
  | steps + 1, A =>
    if 200000000 ≤ A then true
    else
      let B := min 200000000 (if A < 500000 then (A * 102) / 100 else (A * 106) / 100)
      checkReg2Interval tbl A B && checkReg2Loop tbl steps B

private lemma checkReg2Loop_sound (hRH : RiemannHypothesis) {tbl : List Table50Entry}
    (htbl : ∀ k : ℕ, k ≤ 440 →
      let e := tbl.getD (440 - k) (0, 0, 0)
      (e.1 : ℝ) / (scale1T : ℝ) ≤ Chebyshev.theta ((50 * k : ℕ) : ℝ) ∧
      Chebyshev.theta ((50 * k : ℕ) : ℝ) ≤ (e.2.1 : ℝ) / (scale1T : ℝ) ∧
      ∑ p ∈ Nat.primesLE (50 * k), 1 / (p : ℝ) ^ 2 ≤ (e.2.2 : ℝ) / (scale1T : ℝ)) :
    ∀ steps A : ℕ, 100000 ≤ A → checkReg2Loop tbl steps A = true →
      ∀ N : ℕ, N.IsColossallyAbundant → 720720 ≤ N →
        A ≤ N.greatestPrimeFactor → N.greatestPrimeFactor < 200000000 →
        N.robinQuotient < Real.exp Real.eulerMascheroniConstant := by
  intro steps
  induction steps with
  | zero =>
    intro A _ hok N _ _ hAq hq2e8
    simp only [checkReg2Loop, decide_eq_true_eq] at hok
    omega
  | succ s ih =>
    intro A hA100k hok N hca hN hAq hq2e8
    unfold checkReg2Loop at hok
    by_cases hdone : 200000000 ≤ A
    · omega
    · rw [ite_eq_right hdone] at hok
      dsimp only at hok
      simp only [Bool.and_eq_true] at hok
      set B := min 200000000 (if A < 500000 then (A * 102) / 100 else (A * 106) / 100)
      have hAB : A ≤ B := by
        dsimp [B]
        refine le_min (by omega) ?_
        split_ifs <;> omega
      have hB_2e8 : B ≤ 200000000 := min_le_left _ _
      by_cases hqB : N.greatestPrimeFactor ≤ B
      · exact checkReg2Interval_sound hRH htbl hA100k hAB hB_2e8 hok.1 N hca hN hAq hqB
      · exact ih B (hA100k.trans hAB) hok.2 N hca hN (by omega) hq2e8

def checkReg2Cert : Bool :=
  match runRange table50Step 22000 15 1 (0, 0, 0, [(0, 0, 0)]) with
  | none => false
  | some (_, _, _, tbl) => checkReg2Loop tbl 200 100000

private theorem checkReg2Cert_ok : checkReg2Cert = true := by decide +kernel

/-- **Regime 2 ($100{,}000 \le q \le 200{,}000{,}000$)**: under `RiemannHypothesis`, every CA
number `N ≥ 720720` with `100000 ≤ N.greatestPrimeFactor ≤ 200000000` satisfies
`N.robinQuotient < Real.exp γ`. -/
theorem robinQuotient_lt_exp_gamma_of_regime2 (hRH : RiemannHypothesis) {N : ℕ}
    (hca : N.IsColossallyAbundant) (hN : 720720 ≤ N)
    (hq1 : 100000 ≤ N.greatestPrimeFactor) (hq2 : N.greatestPrimeFactor ≤ 200000000) :
    N.robinQuotient < Real.exp Real.eulerMascheroniConstant := by
  have hcert := checkReg2Cert_ok
  unfold checkReg2Cert at hcert
  cases hrun : runRange table50Step 22000 15 1 (0, 0, 0, [(0, 0, 0)]) with
  | none => rw [hrun] at hcert; simp at hcert
  | some st =>
    rw [hrun] at hcert; dsimp only at hcert
    rcases st with ⟨a, b, c, tbl⟩
    have hinv0 : Table50Inv 1 (0, 0, 0, [(0, 0, 0)]) := by
      refine ⟨le_rfl, ?_, ?_, ?_, fun k hk ↦ ?_⟩
      · simp
      · simp
      · simp
      · have hk0 : k = 0 := by omega
        subst hk0
        simp
    have hfin := runRange_sound Table50Inv (fun m st out hm1 hm2 ↦ table50Step_sound m st out hm1 hm2)
      15 1 (0, 0, 0, [(0, 0, 0)]) (a, b, c, tbl) le_rfl (by omega) hinv0 hrun
    have hm : min (22000 + 1) (1 + 2 ^ 15) = 22001 := by decide
    rw [hm] at hfin
    rcases hfin with ⟨_, _, _, _, htbl⟩
    have htbl' : ∀ k : ℕ, k ≤ 440 →
        let e := tbl.getD (440 - k) (0, 0, 0)
        (e.1 : ℝ) / (scale1T : ℝ) ≤ Chebyshev.theta ((50 * k : ℕ) : ℝ) ∧
        Chebyshev.theta ((50 * k : ℕ) : ℝ) ≤ (e.2.1 : ℝ) / (scale1T : ℝ) ∧
        ∑ p ∈ Nat.primesLE (50 * k), 1 / (p : ℝ) ^ 2 ≤ (e.2.2 : ℝ) / (scale1T : ℝ) := fun k hk ↦ by
      simpa using htbl k (by omega)
    have hq_pr : (N.greatestPrimeFactor).Prime := Nat.greatestPrimeFactor_prime (by omega)
    have hnotpr : ¬ Nat.Prime 200000000 := fun hp ↦ by
      have h := hp.eq_one_or_self_of_dvd 2 (by norm_num)
      omega
    have hq_ne : N.greatestPrimeFactor ≠ 200000000 := fun h ↦ hnotpr (h ▸ hq_pr)
    exact checkReg2Loop_sound hRH htbl' 200 100000 le_rfl hcert N hca hN hq1 (by omega)

end MathPapers.RobinLagariasDivisorBounds
