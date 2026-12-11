module

public import Mathlib.NumberTheory.Chebyshev
public import PaperLib.NumberTheory.ColossallyAbundant.Basic
public import PaperLib.NumberTheory.ColossallyAbundant.RobinClasses
public import RobinLagariasDivisorBounds.CAStructure
public import RobinLagariasDivisorBounds.CertArith

/-!
# Verified Kernel Certificates for Regime 0 ($q = 13$) and Regime 1 ($17 \le q \le 100{,}000$)

Unconditional `decide +kernel` certificates proving $G(N) < e^\gamma$ for every colossally
abundant number $N \ge 720{,}720$ with largest prime factor $q = p_{\max}(N) \le 100{,}000$.
-/

open Finset Real
open scoped ArithmeticFunction

public section

namespace MathPapers.RobinLagariasDivisorBounds

/-! ### 1. Regime 0 ($q = 13$): Exhaustive Finite Check -/

private def regime0ExpsCert : Bool :=
  (logRatUb1T (13 ^ 2 - 1) (13 ^ 2 - 13) 9 * logNatUb1T 2 8 <
    logRatLb1T (2 ^ 5 - 1) (2 ^ 5 - 2) 9 * logNatLb1T 13 8) &&
  (logRatUb1T (2 ^ 7 - 1) (2 ^ 7 - 2) 9 * logNatUb1T 17 8 <
    logRatLb1T (17 ^ 2 - 1) (17 ^ 2 - 17) 9 * logNatLb1T 2 8) &&
  (logRatUb1T (13 ^ 2 - 1) (13 ^ 2 - 13) 9 * logNatUb1T 3 8 <
    logRatLb1T (3 ^ 3 - 1) (3 ^ 3 - 3) 9 * logNatLb1T 13 8) &&
  (logRatUb1T (3 ^ 5 - 1) (3 ^ 5 - 3) 9 * logNatUb1T 17 8 <
    logRatLb1T (17 ^ 2 - 1) (17 ^ 2 - 17) 9 * logNatLb1T 3 8) &&
  (logRatUb1T (5 ^ 4 - 1) (5 ^ 4 - 5) 9 * logNatUb1T 17 8 <
    logRatLb1T (17 ^ 2 - 1) (17 ^ 2 - 17) 9 * logNatLb1T 5 8) &&
  (logRatUb1T (7 ^ 3 - 1) (7 ^ 3 - 7) 9 * logNatUb1T 17 8 <
    logRatLb1T (17 ^ 2 - 1) (17 ^ 2 - 17) 9 * logNatLb1T 7 8) &&
  (logRatUb1T (11 ^ 3 - 1) (11 ^ 3 - 11) 9 * logNatUb1T 17 8 <
    logRatLb1T (17 ^ 2 - 1) (17 ^ 2 - 17) 9 * logNatLb1T 11 8) &&
  (logRatUb1T (13 ^ 3 - 1) (13 ^ 3 - 13) 9 * logNatUb1T 17 8 <
    logRatLb1T (17 ^ 2 - 1) (17 ^ 2 - 17) 9 * logNatLb1T 13 8)

private theorem regime0ExpsCert_ok : regime0ExpsCert = true := by decide +kernel

@[expose] def checkLogGapCand (K logI_ub logN_lb : ℕ) : Bool :=
  let ok1 := decide (scale1T ≤ logN_lb)
  let ll := logFracLb1T logN_lb scale1T K
  let ok2 := decide (scale1T ≤ ll)
  let lll := logFracLb1T ll scale1T K
  ok1 && ok2 && decide (logI_ub < gammaLb1T + lll)

private lemma checkLogGapCand_sound {K N logI_ub logN_lb : ℕ} (hN0 : 0 < N)
    (hok : checkLogGapCand K logI_ub logN_lb = true)
    (hI : Real.log (N.abundancyIndex : ℝ) ≤ (logI_ub : ℝ) / (scale1T : ℝ))
    (hN : (logN_lb : ℝ) / (scale1T : ℝ) ≤ Real.log (N : ℝ)) :
    N.robinQuotient < Real.exp Real.eulerMascheroniConstant := by
  unfold checkLogGapCand at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨h1, h2⟩, hgap⟩
  have hs_pos : (0 : ℝ) < (scale1T : ℝ) := by norm_num [scale1T]
  have hs_nat : 0 < scale1T := scale1T_pos
  set ll := logFracLb1T logN_lb scale1T K
  set lll := logFracLb1T ll scale1T K
  have hlogN_ge1 : (1 : ℝ) ≤ (logN_lb : ℝ) / (scale1T : ℝ) := by
    rw [le_div_iff₀ hs_pos, one_mul]; exact_mod_cast h1
  have hloglog_ge1 : (1 : ℝ) ≤ (ll : ℝ) / (scale1T : ℝ) := by
    rw [le_div_iff₀ hs_pos, one_mul]; exact_mod_cast h2
  have hll_lb : (ll : ℝ) / (scale1T : ℝ) ≤ Real.log (Real.log (N : ℝ)) :=
    (logFracLb1T_le hs_nat h1 (K := K)).trans (Real.log_le_log (by linarith) hN)
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    have hpos_logN : 0 < Real.log (N : ℝ) := by linarith
    have : Real.log 1 < Real.log (Real.log (N : ℝ)) := by linarith [Real.log_one]
    exact (Real.log_lt_log_iff (by norm_num) hpos_logN).mp this
  have hlll_lb : (lll : ℝ) / (scale1T : ℝ) ≤ Real.log (Real.log (Real.log (N : ℝ))) :=
    (logFracLb1T_le hs_nat h2 (K := K)).trans (Real.log_le_log (by linarith) hll_lb)
  have hgamma_lb : (gammaLb1T : ℝ) / (scale1T : ℝ) ≤ Real.eulerMascheroniConstant := by
    have : (gammaLb1T : ℝ) / (scale1T : ℝ) = (577215 : ℝ) / 10 ^ 6 := by
      norm_num [gammaLb1T, scale1T]
    linarith [eulerMascheroni_gt_577215]
  have hgap_r : (logI_ub : ℝ) / (scale1T : ℝ) <
      (gammaLb1T : ℝ) / (scale1T : ℝ) + (lll : ℝ) / (scale1T : ℝ) := by
    have hnat : (logI_ub : ℝ) < (gammaLb1T : ℝ) + (lll : ℝ) := by exact_mod_cast hgap
    rw [← add_div]
    exact div_lt_div_of_pos_right hnat hs_pos
  have hI_pos : 0 < (N.abundancyIndex : ℝ) := by exact_mod_cast Nat.abundancyIndex_pos hN0
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_gt1
  have hlog_div : Real.log ((N.abundancyIndex : ℝ) / Real.log (Real.log (N : ℝ))) <
      Real.eulerMascheroniConstant := by
    rw [Real.log_div hI_pos.ne' hll_pos.ne']
    linarith
  rw [Nat.robinQuotient_def]
  exact (Real.log_lt_iff_lt_exp (div_pos hI_pos hll_pos)).mp hlog_div

@[expose] def reg0LogI (a2 a3 a5 : ℕ) : ℕ :=
  logRatUb1T (2 ^ (a2 + 1) - 1) (2 ^ a2 * (2 - 1)) 9 +
  logRatUb1T (3 ^ (a3 + 1) - 1) (3 ^ a3 * (3 - 1)) 9 +
  logRatUb1T (5 ^ (a5 + 1) - 1) (5 ^ a5 * (5 - 1)) 9 +
  logRatUb1T (7 ^ (1 + 1) - 1) (7 ^ 1 * (7 - 1)) 9 +
  logRatUb1T (11 ^ (1 + 1) - 1) (11 ^ 1 * (11 - 1)) 9 +
  logRatUb1T (13 ^ (1 + 1) - 1) (13 ^ 1 * (13 - 1)) 9

@[expose] def reg0LogN (a2 a3 a5 : ℕ) : ℕ :=
  a2 * logNatLb1T 2 8 + a3 * logNatLb1T 3 8 + a5 * logNatLb1T 5 8 +
  logNatLb1T 7 8 + logNatLb1T 11 8 + logNatLb1T 13 8

private def checkReg0Cand (a2 a3 a5 : ℕ) : Bool :=
  checkLogGapCand 8 (reg0LogI a2 a3 a5) (reg0LogN a2 a3 a5)

private def regime0RobinCert : Bool :=
  checkReg0Cand 4 2 1 && checkReg0Cand 4 2 2 && checkReg0Cand 4 3 1 && checkReg0Cand 4 3 2 &&
  checkReg0Cand 5 2 1 && checkReg0Cand 5 2 2 && checkReg0Cand 5 3 1 && checkReg0Cand 5 3 2

private theorem regime0RobinCert_ok : regime0RobinCert = true := by decide +kernel

private lemma euler_factor_real {p a : ℕ} (hp : p.Prime) :
    ((p : ℝ) / ((p : ℝ) - 1)) * (1 - 1 / (p : ℝ) ^ (a + 1)) =
      ((p ^ (a + 1) - 1 : ℕ) : ℝ) / ((p ^ a * (p - 1) : ℕ) : ℝ) := by
  have hp1 : 1 ≤ p := hp.pos
  have hap1 : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ hp1
  rw [Nat.cast_sub hap1, Nat.cast_mul, Nat.cast_sub hp1]
  push_cast
  have hp_r : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    linarith
  have hpa : (p : ℝ) ^ a ≠ 0 := pow_ne_zero _ hp_r
  field_simp [hp_r, hpm1, hpa]
  rw [pow_succ']
  ring

private lemma sum_six_primes (f : ℕ → ℝ) :
    ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), f p =
      f 2 + f 3 + f 5 + f 7 + f 11 + f 13 := by
  simp only [Finset.sum_insert (by simp : (2 : ℕ) ∉ ({3, 5, 7, 11, 13} : Finset ℕ)),
    Finset.sum_insert (by simp : (3 : ℕ) ∉ ({5, 7, 11, 13} : Finset ℕ)),
    Finset.sum_insert (by simp : (5 : ℕ) ∉ ({7, 11, 13} : Finset ℕ)),
    Finset.sum_insert (by simp : (7 : ℕ) ∉ ({11, 13} : Finset ℕ)),
    Finset.sum_insert (by simp : (11 : ℕ) ∉ ({13} : Finset ℕ)),
    Finset.sum_singleton]
  ring

private lemma reg0_logI_le {N a2 a3 a5 : ℕ} (hN0 : 0 < N)
    (hpf : N.primeFactors = {2, 3, 5, 7, 11, 13})
    (h2 : N.factorization 2 = a2) (h3 : N.factorization 3 = a3) (h5 : N.factorization 5 = a5)
    (h7 : N.factorization 7 = 1) (h11 : N.factorization 11 = 1) (h13 : N.factorization 13 = 1)
    (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha5 : 1 ≤ a5) :
    Real.log (N.abundancyIndex : ℝ) ≤ (reg0LogI a2 a3 a5 : ℝ) / (scale1T : ℝ) := by
  have hlogI_eq : Real.log (N.abundancyIndex : ℝ) =
      ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ),
        Real.log ((((p ^ (N.factorization p + 1) - 1 : ℕ) : ℝ) /
          ((p ^ N.factorization p * (p - 1) : ℕ) : ℝ))) := by
    rw [Nat.cast_abundancyIndex_eq_abundancyEulerProd_mul hN0.ne',
      Nat.abundancyEulerProd_def, ← Finset.prod_mul_distrib, hpf, Real.log_prod]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_pr : p.Prime := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [euler_factor_real hp_pr]
    · intro p hp
      have hp_pr : p.Prime := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      have hp_r : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pr.ne_zero
      have h1_lt : (1 : ℝ) < (p : ℝ) ^ (N.factorization p + 1) := one_lt_pow₀ (by linarith) (by omega)
      have hfac_pos : 0 < 1 - 1 / (p : ℝ) ^ (N.factorization p + 1) := by
        rw [sub_pos, div_lt_one (by positivity)]
        exact h1_lt
      exact mul_ne_zero (div_ne_zero hp_r (by linarith)) hfac_pos.ne'
  have hterm : ∀ p a : ℕ, 2 ≤ p → 1 ≤ a →
      Real.log (((p ^ (a + 1) - 1 : ℕ) : ℝ) / ((p ^ a * (p - 1) : ℕ) : ℝ)) ≤
        ((logRatUb1T (p ^ (a + 1) - 1) (p ^ a * (p - 1)) 9 : ℕ) : ℝ) / (scale1T : ℝ) := by
    intro p a hp ha
    have hpa_pos : 0 < p ^ a * (p - 1) := mul_pos (pow_pos (by omega) a) (by omega)
    have h1 : p ^ a * (p - 1) ≤ p ^ (a + 1) - 1 := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
      have : 1 ≤ p ^ a := Nat.one_le_pow _ _ (by omega)
      omega
    have h2 : p ^ (a + 1) - 1 < 2 * (p ^ a * (p - 1)) := by
      have hpa : 1 ≤ p ^ a := Nat.one_le_pow _ _ (by omega)
      have hpow_mul : p ^ (a + 1) = p * p ^ a := pow_succ' p a
      have h2pa : 2 * p ^ a ≤ p ^ (a + 1) := by
        rw [hpow_mul]
        exact Nat.mul_le_mul_right _ hp
      have hdist : p ^ a * (p - 1) = p ^ (a + 1) - p ^ a := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
      rw [hdist]
      omega
    exact le_logRatUb1T hpa_pos h1 h2 (by norm_num)
  rw [hlogI_eq, sum_six_primes, h2, h3, h5, h7, h11, h13]
  unfold reg0LogI
  simp only [Nat.cast_add, add_div]
  have hb2 := hterm 2 a2 (by omega) ha2
  have hb3 := hterm 3 a3 (by omega) ha3
  have hb5 := hterm 5 a5 (by omega) ha5
  have hb7 := hterm 7 1 (by omega) le_rfl
  have hb11 := hterm 11 1 (by omega) le_rfl
  have hb13 := hterm 13 1 (by omega) le_rfl
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hb2 hb3) hb5) hb7) hb11) hb13

private lemma reg0_logN_le {N a2 a3 a5 : ℕ} (hN0 : 0 < N)
    (hpf : N.primeFactors = {2, 3, 5, 7, 11, 13})
    (h2 : N.factorization 2 = a2) (h3 : N.factorization 3 = a3) (h5 : N.factorization 5 = a5)
    (h7 : N.factorization 7 = 1) (h11 : N.factorization 11 = 1) (h13 : N.factorization 13 = 1) :
    (reg0LogN a2 a3 a5 : ℝ) / (scale1T : ℝ) ≤ Real.log (N : ℝ) := by
  have hlogN_eq : Real.log (N : ℝ) = ∑ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ),
      (N.factorization p : ℝ) * Real.log (p : ℝ) := by
    have hprod : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
      (Nat.prod_factorization_pow_eq_self hN0.ne').symm
    conv_lhs => rw [hprod]
    rw [Nat.cast_prod, Real.log_prod]
    · simp_rw [Nat.cast_pow, Real.log_pow, hpf]
    · intro p hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      simp only [Nat.cast_pow]
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp_pr.ne_zero)
  rw [hlogN_eq, sum_six_primes, h2, h3, h5, h7, h11, h13]
  unfold reg0LogN
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, one_mul, add_div, mul_div_assoc]
  have ht2 := mul_le_mul_of_nonneg_left (logNatLb1T_le (n := 2) (K := 8) (by norm_num))
    (Nat.cast_nonneg a2)
  have ht3 := mul_le_mul_of_nonneg_left (logNatLb1T_le (n := 3) (K := 8) (by norm_num))
    (Nat.cast_nonneg a3)
  have ht5 := mul_le_mul_of_nonneg_left (logNatLb1T_le (n := 5) (K := 8) (by norm_num))
    (Nat.cast_nonneg a5)
  have ht7 := logNatLb1T_le (n := 7) (K := 8) (by norm_num)
  have ht11 := logNatLb1T_le (n := 11) (K := 8) (by norm_num)
  have ht13 := logNatLb1T_le (n := 13) (K := 8) (by norm_num)
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add ht2 ht3) ht5) ht7) ht11) ht13

private lemma checkReg0Cand_sound {N a2 a3 a5 : ℕ} (hok : checkReg0Cand a2 a3 a5 = true)
    (hN0 : 0 < N) (hpf : N.primeFactors = {2, 3, 5, 7, 11, 13})
    (h2 : N.factorization 2 = a2) (h3 : N.factorization 3 = a3) (h5 : N.factorization 5 = a5)
    (h7 : N.factorization 7 = 1) (h11 : N.factorization 11 = 1) (h13 : N.factorization 13 = 1)
    (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha5 : 1 ≤ a5) :
    N.robinQuotient < Real.exp Real.eulerMascheroniConstant :=
  checkLogGapCand_sound hN0 hok
    (reg0_logI_le hN0 hpf h2 h3 h5 h7 h11 h13 ha2 ha3 ha5)
    (reg0_logN_le hN0 hpf h2 h3 h5 h7 h11 h13)

/-- **Regime 0**: every CA number `N ≥ 720720` with `N.greatestPrimeFactor = 13` satisfies
`N.robinQuotient < Real.exp Real.eulerMascheroniConstant`. -/
theorem robinQuotient_lt_exp_gamma_of_regime0 {N : ℕ} (hca : N.IsColossallyAbundant)
    (hN : 720720 ≤ N) (hq : N.greatestPrimeFactor = 13) :
    N.robinQuotient < Real.exp Real.eulerMascheroniConstant := by
  have hN0 : 0 < N := by omega
  have hN2 : 2 ≤ N := by omega
  obtain ⟨ε, _, hεN⟩ := id hca
  have hpf : N.primeFactors = {2, 3, 5, 7, 11, 13} := by
    rw [PaperLib.ArithmeticFunction.primeFactors_eq_primesLE_of_isColossallyAbundant hca hN2, hq]
    decide
  have hq'_fac : N.factorization 17 = 0 := by
    by_contra hne
    have hmem : 17 ∈ N.primeFactors := Nat.support_factorization N ▸ Finsupp.mem_support_iff.mpr hne
    rw [hpf] at hmem
    revert hmem; decide
  have hε_lb : Nat.caCriticalParam 17 1 ≤ ε := by
    have h := ((Nat.isColossallyAbundantAt_iff_factorization hεN.pos).mp hεN 17 (by decide)).2
    rwa [hq'_fac, zero_add] at h
  have h13_ge1 : 1 ≤ N.factorization 13 := by
    have hmem : 13 ∈ N.primeFactors := by rw [hpf]; decide
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization N ▸ hmem))
  have hε_ub : ε ≤ Nat.caCriticalParam 13 1 := by
    have h := ((Nat.isColossallyAbundantAt_iff_factorization hεN.pos).mp hεN 13 (by decide)).1 h13_ge1
    rcases eq_or_lt_of_le h13_ge1 with h1 | hgt
    · rw [← h1] at h; exact h
    · exact h.trans (Nat.caCriticalParam_strictAnti_right (by decide) le_rfl hgt).le
  have hcrit := regime0ExpsCert_ok
  unfold regime0ExpsCert at hcrit
  simp only [Bool.and_eq_true] at hcrit
  rcases hcrit with ⟨⟨⟨⟨⟨⟨⟨hc2lo, hc2hi⟩, hc3lo⟩, hc3hi⟩, hc5hi⟩, hc7hi⟩, hc11hi⟩, hc13hi⟩
  have h_bound : ∀ p amin amax : ℕ, p.Prime → 1 ≤ amin → amin ≤ amax → p ∈ N.primeFactors →
      (amin = 1 ∨ Nat.caCriticalParam 13 1 < Nat.caCriticalParam p amin) →
      Nat.caCriticalParam p (amax + 1) < Nat.caCriticalParam 17 1 →
      amin ≤ N.factorization p ∧ N.factorization p ≤ amax := by
    intro p amin amax hp hamin _ hmem hlo hhi
    have hp1 : 1 ≤ N.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization N ▸ hmem))
    have hloc := (Nat.isColossallyAbundantAt_iff_factorization hεN.pos).mp hεN p hp
    constructor
    · rcases hlo with rfl | hlo_lt
      · exact hp1
      · by_contra! hlt
        have hap1 : N.factorization p + 1 ≤ amin := hlt
        have hcmp : Nat.caCriticalParam p amin ≤ Nat.caCriticalParam p (N.factorization p + 1) := by
          rcases eq_or_lt_of_le hap1 with h | h
          · rw [h]
          · exact (Nat.caCriticalParam_strictAnti_right hp (by omega) h).le
        linarith [hloc.2]
    · by_contra! hlt
      have hap : amax + 1 ≤ N.factorization p := hlt
      have hcmp : Nat.caCriticalParam p (N.factorization p) ≤ Nat.caCriticalParam p (amax + 1) := by
        rcases eq_or_lt_of_le hap with h | h
        · rw [← h]
        · exact (Nat.caCriticalParam_strictAnti_right hp (by omega) h).le
      linarith [hloc.1 hp1]
  have h2 := h_bound 2 4 5 (by decide) (by omega) (by omega) (by rw [hpf]; decide)
    (Or.inr (caCrit_lt_of_natCert (by decide) (by decide) (by omega) (by omega)
      (by simpa using hc2lo)))
    (caCrit_lt_of_natCert (by decide) (by decide) (by omega) (by omega) (by simpa using hc2hi))
  have h3 := h_bound 3 2 3 (by decide) (by omega) (by omega) (by rw [hpf]; decide)
    (Or.inr (caCrit_lt_of_natCert (by decide) (by decide) (by omega) (by omega)
      (by simpa using hc3lo)))
    (caCrit_lt_of_natCert (by decide) (by decide) (by omega) (by omega) (by simpa using hc3hi))
  have h5 := h_bound 5 1 2 (by decide) (by omega) (by omega) (by rw [hpf]; decide)
    (Or.inl rfl)
    (caCrit_lt_of_natCert (by decide) (by decide) (by omega) (by omega) (by simpa using hc5hi))
  have h7 := h_bound 7 1 1 (by decide) (by omega) (by omega) (by rw [hpf]; decide)
    (Or.inl rfl)
    (caCrit_lt_of_natCert (by decide) (by decide) (by omega) (by omega) (by simpa using hc7hi))
  have h11 := h_bound 11 1 1 (by decide) (by omega) (by omega) (by rw [hpf]; decide)
    (Or.inl rfl)
    (caCrit_lt_of_natCert (by decide) (by decide) (by omega) (by omega) (by simpa using hc11hi))
  have h13 := h_bound 13 1 1 (by decide) (by omega) (by omega) (by rw [hpf]; decide)
    (Or.inl rfl)
    (caCrit_lt_of_natCert (by decide) (by decide) (by omega) (by omega) (by simpa using hc13hi))
  have h7eq : N.factorization 7 = 1 := by omega
  have h11eq : N.factorization 11 = 1 := by omega
  have h13eq : N.factorization 13 = 1 := by omega
  have hrob := regime0RobinCert_ok
  unfold regime0RobinCert at hrob
  simp only [Bool.and_eq_true] at hrob
  rcases hrob with ⟨⟨⟨⟨⟨⟨⟨c421, c422⟩, c431⟩, c432⟩, c521⟩, c522⟩, c531⟩, c532⟩
  rcases show N.factorization 2 = 4 ∨ N.factorization 2 = 5 by omega with ha2 | ha2 <;>
  rcases show N.factorization 3 = 2 ∨ N.factorization 3 = 3 by omega with ha3 | ha3 <;>
  rcases show N.factorization 5 = 1 ∨ N.factorization 5 = 2 by omega with ha5 | ha5
  · exact checkReg0Cand_sound c421 hN0 hpf ha2 ha3 ha5 h7eq h11eq h13eq (by omega) (by omega) (by omega)
  · exact checkReg0Cand_sound c422 hN0 hpf ha2 ha3 ha5 h7eq h11eq h13eq (by omega) (by omega) (by omega)
  · exact checkReg0Cand_sound c431 hN0 hpf ha2 ha3 ha5 h7eq h11eq h13eq (by omega) (by omega) (by omega)
  · exact checkReg0Cand_sound c432 hN0 hpf ha2 ha3 ha5 h7eq h11eq h13eq (by omega) (by omega) (by omega)
  · exact checkReg0Cand_sound c521 hN0 hpf ha2 ha3 ha5 h7eq h11eq h13eq (by omega) (by omega) (by omega)
  · exact checkReg0Cand_sound c522 hN0 hpf ha2 ha3 ha5 h7eq h11eq h13eq (by omega) (by omega) (by omega)
  · exact checkReg0Cand_sound c531 hN0 hpf ha2 ha3 ha5 h7eq h11eq h13eq (by omega) (by omega) (by omega)
  · exact checkReg0Cand_sound c532 hN0 hpf ha2 ha3 ha5 h7eq h11eq h13eq (by omega) (by omega) (by omega)

/-! ### 2. Regime 1 ($17 \le q \le 100{,}000$): Unconditional Block-Cached Kernel Certificate -/

private lemma ca_factorization_eq_one_of_gt_460 {N : ℕ} (hca : N.IsColossallyAbundant)
    (hN2 : 2 ≤ N) (hq : N.greatestPrimeFactor ≤ 100000) {p : ℕ}
    (hp : p ∈ Nat.primesLE N.greatestPrimeFactor) (h460 : 460 < p) :
    N.factorization p = 1 := by
  have h100003_pr : (100003 : ℕ).Prime :=
    (isPrimeFast_iff (by norm_num)).mp (by decide +kernel : isPrimeFast 100003 = true)
  have hq'_le : Nat.nextPrime N.greatestPrimeFactor ≤ 100003 :=
    Nat.nextPrime_le_of_prime_gt h100003_pr (by omega)
  have hsq : Real.sqrt (2 * ((Nat.nextPrime N.greatestPrimeFactor : ℝ) + 1)) < (p : ℝ) := by
    rw [Real.sqrt_lt' (by exact_mod_cast (by omega : 0 < p))]
    have h1 : (Nat.nextPrime N.greatestPrimeFactor : ℝ) ≤ 100003 := by exact_mod_cast hq'_le
    have h2 : (461 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 461 ≤ p)
    nlinarith
  exact ca_factorization_eq_one_of_gt_sqrt_two hca hN2 hp hsq

private lemma caCriticalParam_one_antitone {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q) :
    Nat.caCriticalParam q 1 ≤ Nat.caCriticalParam p 1 := by
  rw [Nat.caCriticalParam_one hp, Nat.caCriticalParam_one hq]
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have hpq_r : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast hpq
  have hlog_num : Real.log (1 + 1 / (q : ℝ)) ≤ Real.log (1 + 1 / (p : ℝ)) := by
    refine Real.log_le_log (by positivity) ?_
    gcongr
  have hlog_den : Real.log (p : ℝ) ≤ Real.log (q : ℝ) :=
    Real.log_le_log (by linarith) hpq_r
  have hp_nonneg : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
  exact div_le_div₀ (Real.log_nonneg (by linarith))
    hlog_num (Real.log_pos (by linarith)) hlog_den

private lemma abundancyFactor_mono_exp {p a amax : ℕ} (hp : p.Prime) (h : a ≤ amax) :
    ((p ^ (a + 1) - 1 : ℕ) : ℝ) / ((p ^ a * (p - 1) : ℕ) : ℝ) ≤
      ((p ^ (amax + 1) - 1 : ℕ) : ℝ) / ((p ^ amax * (p - 1) : ℕ) : ℝ) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have h1 : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ hp.pos
  have h2 : 1 ≤ p ^ (amax + 1) := Nat.one_le_pow _ _ hp.pos
  rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub hp.pos,
    Nat.cast_sub h2, Nat.cast_mul, Nat.cast_sub hp.pos]
  push_cast
  have hpow_le : (p : ℝ) ^ a ≤ (p : ℝ) ^ amax := pow_le_pow_right₀ (by linarith) h
  have heq : ∀ k : ℕ, ((p : ℝ) ^ (k + 1) - 1) / ((p : ℝ) ^ k * ((p : ℝ) - 1)) =
      ((p : ℝ) - ((p : ℝ) ^ k)⁻¹) / ((p : ℝ) - 1) := fun k ↦ by
    have hpk0 : (p : ℝ) ^ k ≠ 0 := (pow_pos hp_pos k).ne'
    have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hpk0, hpm1]
    rw [pow_succ']
    ring
  rw [heq a, heq amax]
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  have := inv_anti₀ (pow_pos hp_pos a) hpow_le
  linarith

def nextPrimeInLoop (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | steps + 1 => if isPrimeFast k then k else nextPrimeInLoop (k + 1) steps

def nextPrimeIn (q bound : ℕ) : ℕ :=
  nextPrimeInLoop (q + 1) bound

private lemma nextPrimeInLoop_spec (steps k p : ℕ)
    (hk : k + steps ≤ 100201) (hres : nextPrimeInLoop k steps = p) (hp : 0 < p) :
    p.Prime ∧ k ≤ p ∧ ∀ m : ℕ, k ≤ m → m < p → ¬ m.Prime := by
  induction steps generalizing k with
  | zero =>
    simp only [nextPrimeInLoop] at hres
    omega
  | succ s ih =>
    unfold nextPrimeInLoop at hres
    by_cases hpf : isPrimeFast k = true
    · rw [ite_eq_left hpf] at hres
      have hk_pr : k.Prime := (isPrimeFast_iff (by omega)).mp hpf
      exact hres ▸ ⟨hk_pr, le_rfl, fun m hkm hmp _ ↦ by omega⟩
    · rw [ite_eq_right hpf] at hres
      have hk_np : ¬ k.Prime := fun hpr ↦ hpf ((isPrimeFast_iff (by omega)).mpr hpr)
      obtain ⟨hp_pr, hk1p, hno⟩ := ih (k + 1) (by omega) hres
      refine ⟨hp_pr, by omega, fun m hkm hmp ↦ ?_⟩
      rcases eq_or_lt_of_le hkm with rfl | hgt
      · exact hk_np
      · exact hno m hgt hmp

private lemma nextPrimeIn_eq_nextPrime {B bound p : ℕ} (hbd : B + bound ≤ 100200)
    (hres : nextPrimeIn B bound = p) (hp : 0 < p) :
    Nat.nextPrime B = p := by
  obtain ⟨hp_pr, hBp, hno⟩ := nextPrimeInLoop_spec bound (B + 1) p (by omega) hres hp
  exact Nat.nextPrime_eq_iff.mpr ⟨hp_pr, by omega, fun m h1 h2 ↦ hno m h1 h2⟩

def critLt65 (q a q' b : ℕ) : Bool :=
  logRatUb1T (q ^ (a + 1) - 1) (q ^ (a + 1) - q) 6 * logNatUb1T q' 5 <
    logRatLb1T (q' ^ (b + 1) - 1) (q' ^ (b + 1) - q') 6 * logNatLb1T q 5

def findAMinLoop (q0 p : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | steps + 1, a => if critLt65 q0 1 p (a + 1) then findAMinLoop q0 p steps (a + 1) else a

def findAMaxLoop (Bp p : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | steps + 1, a => if critLt65 p (a + 1) Bp 1 then a else findAMaxLoop Bp p steps (a + 1)

def verifyBlock460Loop (q0 Bp : ℕ) : List ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | [], accI, accN => some (accI, accN)
  | p :: rest, accI, accN =>
    if p ≤ q0 then
      let amin := findAMinLoop q0 p 40 1
      let amax := findAMaxLoop Bp p 40 1
      let ok := decide (1 ≤ amin) && decide (amin ≤ amax) &&
        ((amin == 1) || critLt65 q0 1 p amin) &&
        critLt65 p (amax + 1) Bp 1
      if ok then
        verifyBlock460Loop q0 Bp rest
          (accI + logRatUb1T (p ^ (amax + 1) - 1) (p ^ amax * (p - 1)) 5)
          (accN + amin * logNatLb1T p 5)
      else none
    else verifyBlock460Loop q0 Bp rest accI accN

def verifyBlock460 (q0 Bp : ℕ) : Option (ℕ × ℕ) :=
  verifyBlock460Loop q0 Bp primes460 0 0

private lemma verifyBlock460Loop_sound {N q0 q Bp outI outN : ℕ}
    (hca : N.IsColossallyAbundant) (hN : 720720 ≤ N) (hq_eq : q = N.greatestPrimeFactor)
    (hq0_pr : q0.Prime) (hBp_pr : Bp.Prime) (hq0_q : q0 ≤ q) (hq'_Bp : Nat.nextPrime q ≤ Bp)
    (l : List ℕ) (hl_pr : ∀ p ∈ l, p.Prime ∧ p ≤ 460) (hl_nd : l.Nodup)
    (hiff : ∀ p ∈ l, p ≤ q ↔ p ≤ q0) :
    ∀ accI accN : ℕ, verifyBlock460Loop q0 Bp l accI accN = some (outI, outN) →
      (accI : ℝ) / (scale1T : ℝ) +
        ∑ p ∈ (l.filter (· ≤ q0)).toFinset,
          Real.log (((p ^ (N.factorization p + 1) - 1 : ℕ) : ℝ) /
            ((p ^ N.factorization p * (p - 1) : ℕ) : ℝ)) ≤
        (outI : ℝ) / (scale1T : ℝ) ∧
      (outN : ℝ) / (scale1T : ℝ) ≤ (accN : ℝ) / (scale1T : ℝ) +
        ∑ p ∈ (l.filter (· ≤ q0)).toFinset,
          (N.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hN2 : 2 ≤ N := by omega
  obtain ⟨ε, _, hεN⟩ := id hca
  have hq_pr : q.Prime := hq_eq ▸ Nat.greatestPrimeFactor_prime hN2
  have hq_mem : q ∈ N.primeFactors := hq_eq ▸ Nat.greatestPrimeFactor_mem_primeFactors hN2
  have hq_pos_fac : 1 ≤ N.factorization q :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization N ▸ hq_mem))
  have hε_ub : ε ≤ Nat.caCriticalParam q0 1 := by
    have h1 := ((Nat.isColossallyAbundantAt_iff_factorization hεN.pos).mp hεN q hq_pr).1 hq_pos_fac
    have h2 : Nat.caCriticalParam q (N.factorization q) ≤ Nat.caCriticalParam q 1 := by
      rcases eq_or_lt_of_le hq_pos_fac with h | h
      · rw [← h]
      · exact (Nat.caCriticalParam_strictAnti_right hq_pr le_rfl h).le
    exact h1.trans (h2.trans (caCriticalParam_one_antitone hq0_pr hq_pr hq0_q))
  have hq'_pr : (Nat.nextPrime q).Prime := Nat.nextPrime_prime q
  have hε_lb : Nat.caCriticalParam Bp 1 ≤ ε := by
    have h1 : ε ≥ Nat.caCriticalParam (Nat.nextPrime q) 1 := by
      have hgt : q < Nat.nextPrime q := Nat.lt_nextPrime q
      have hnot : Nat.nextPrime q ∉ N.primeFactors := fun hmem ↦
        (Nat.le_greatestPrimeFactor_of_mem_primeFactors hmem).not_gt (hq_eq ▸ hgt)
      have hfac0 : N.factorization (Nat.nextPrime q) = 0 :=
        Finsupp.notMem_support_iff.mp (Nat.support_factorization N ▸ hnot)
      have hloc := ((Nat.isColossallyAbundantAt_iff_factorization hεN.pos).mp hεN (Nat.nextPrime q) hq'_pr).2
      rwa [hfac0, zero_add] at hloc
    exact (caCriticalParam_one_antitone hq'_pr hBp_pr hq'_Bp).trans h1
  induction l with
  | nil =>
    intro accI accN hres
    simp only [verifyBlock460Loop, Option.some.injEq, Prod.mk.injEq] at hres
    rcases hres with ⟨rfl, rfl⟩
    simp
  | cons p rest ih =>
    intro accI accN hres
    have hp_pr : p.Prime := (hl_pr p List.mem_cons_self).1
    have hrest_pr : ∀ r ∈ rest, r.Prime ∧ r ≤ 460 := fun r hr ↦ hl_pr r (List.mem_cons_of_mem p hr)
    have hrest_nd : rest.Nodup := (List.nodup_cons.mp hl_nd).2
    have hp_not : p ∉ rest := (List.nodup_cons.mp hl_nd).1
    have hrest_iff : ∀ r ∈ rest, r ≤ q ↔ r ≤ q0 := fun r hr ↦ hiff r (List.mem_cons_of_mem p hr)
    unfold verifyBlock460Loop at hres
    by_cases hpq0 : p ≤ q0
    · rw [ite_eq_left hpq0] at hres
      set amin := findAMinLoop q0 p 40 1
      set amax := findAMaxLoop Bp p 40 1
      set ok := decide (1 ≤ amin) && decide (amin ≤ amax) &&
        ((amin == 1) || critLt65 q0 1 p amin) &&
        critLt65 p (amax + 1) Bp 1
      by_cases hok : ok = true
      · rw [ite_eq_left hok] at hres
        obtain ⟨ihI, ihN⟩ := ih hrest_pr hrest_nd hrest_iff
          (accI + logRatUb1T (p ^ (amax + 1) - 1) (p ^ amax * (p - 1)) 5)
          (accN + amin * logNatLb1T p 5) hres
        simp only [ok, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
        rcases hok with ⟨⟨⟨hamin1, hmin_max⟩, hlo⟩, hhi⟩
        have hpq : p ≤ q := (hiff p List.mem_cons_self).mpr hpq0
        have hp_mem : p ∈ N.primeFactors := by
          rw [PaperLib.ArithmeticFunction.primeFactors_eq_primesLE_of_isColossallyAbundant hca hN2,
            ← hq_eq, Nat.mem_primesLE]
          exact ⟨hpq, hp_pr⟩
        have hp1 : 1 ≤ N.factorization p :=
          Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization N ▸ hp_mem))
        have hloc := (Nat.isColossallyAbundantAt_iff_factorization hεN.pos).mp hεN p hp_pr
        have hamin_le : amin ≤ N.factorization p := by
          rcases hlo with hamin_eq | hlo_cert
          · rw [hamin_eq]; exact hp1
          · have hlt := caCrit_lt_of_natCert_gen (a := 1) (b := amin) (Kr := 6) (Kl := 5)
              hq0_pr hp_pr le_rfl hamin1 (by norm_num) (by norm_num)
              (by simpa [critLt65] using hlo_cert)
            by_contra! hcon
            have hcmp : Nat.caCriticalParam p amin ≤ Nat.caCriticalParam p (N.factorization p + 1) := by
              rcases eq_or_lt_of_le (show N.factorization p + 1 ≤ amin from hcon) with h | h
              · rw [h]
              · exact (Nat.caCriticalParam_strictAnti_right hp_pr (by omega) h).le
            linarith [hloc.2]
        have hle_amax : N.factorization p ≤ amax := by
          have hlt := caCrit_lt_of_natCert_gen (a := amax + 1) (b := 1) (Kr := 6) (Kl := 5)
            hp_pr hBp_pr (by omega) le_rfl (by norm_num) (by norm_num)
            (by simpa [critLt65] using hhi)
          by_contra! hcon
          have hcmp : Nat.caCriticalParam p (N.factorization p) ≤ Nat.caCriticalParam p (amax + 1) := by
            rcases eq_or_lt_of_le (show amax + 1 ≤ N.factorization p from hcon) with h | h
            · rw [← h]
            · exact (Nat.caCriticalParam_strictAnti_right hp_pr (by omega) h).le
          linarith [hloc.1 hp1]
        have hI_p : Real.log (((p ^ (N.factorization p + 1) - 1 : ℕ) : ℝ) /
              ((p ^ N.factorization p * (p - 1) : ℕ) : ℝ)) ≤
            ((logRatUb1T (p ^ (amax + 1) - 1) (p ^ amax * (p - 1)) 5 : ℕ) : ℝ) / (scale1T : ℝ) := by
          have hpos_a : 0 < ((p ^ (N.factorization p + 1) - 1 : ℕ) : ℝ) /
              ((p ^ N.factorization p * (p - 1) : ℕ) : ℝ) := by
            have h1 : 1 < p ^ (N.factorization p + 1) :=
              one_lt_pow₀ hp_pr.one_lt (by omega)
            have h2 : 0 < p ^ N.factorization p * (p - 1) :=
              mul_pos (pow_pos hp_pr.pos _) (Nat.sub_pos_of_lt hp_pr.one_lt)
            exact div_pos (by exact_mod_cast (by omega : 0 < p ^ (N.factorization p + 1) - 1))
              (by exact_mod_cast h2)
          have hlog_mono := Real.log_le_log hpos_a (abundancyFactor_mono_exp hp_pr hle_amax)
          have hden_pos : 0 < p ^ amax * (p - 1) :=
            mul_pos (pow_pos hp_pr.pos _) (Nat.sub_pos_of_lt hp_pr.one_lt)
          have h1 : p ^ amax * (p - 1) ≤ p ^ (amax + 1) - 1 := by
            rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
            have : 1 ≤ p ^ amax := Nat.one_le_pow _ _ hp_pr.pos
            omega
          have h2 : p ^ (amax + 1) - 1 < 2 * (p ^ amax * (p - 1)) := by
            have hp2 : 2 ≤ p := hp_pr.two_le
            have hpa : 1 ≤ p ^ amax := Nat.one_le_pow _ _ hp_pr.pos
            have hpow_mul : p ^ (amax + 1) = p * p ^ amax := pow_succ' p amax
            have h2pa : 2 * p ^ amax ≤ p ^ (amax + 1) := by
              rw [hpow_mul]
              exact Nat.mul_le_mul_right _ hp2
            have hdist : p ^ amax * (p - 1) = p ^ (amax + 1) - p ^ amax := by
              rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
            rw [hdist]
            omega
          exact hlog_mono.trans (le_logRatUb1T hden_pos h1 h2 (by norm_num))
        have hN_p : (amin : ℝ) * (((logNatLb1T p 5 : ℕ) : ℝ) / (scale1T : ℝ)) ≤
            (N.factorization p : ℝ) * Real.log (p : ℝ) := by
          have hl := logNatLb1T_le hp_pr.pos (K := 5)
          have hamin_r : (amin : ℝ) ≤ (N.factorization p : ℝ) := by exact_mod_cast hamin_le
          exact mul_le_mul hamin_r hl (by positivity) (by positivity)
        have hflt : ((p :: rest).filter (· ≤ q0)).toFinset =
            insert p (rest.filter (· ≤ q0)).toFinset := by
          ext r
          simp only [List.mem_toFinset, List.mem_filter, List.mem_cons, Finset.mem_insert,
            decide_eq_true_eq]
          constructor
          · rintro ⟨rfl | hr, hrq⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hr, hrq⟩
          · rintro (rfl | ⟨hr, hrq⟩)
            · exact ⟨Or.inl rfl, hpq0⟩
            · exact ⟨Or.inr hr, hrq⟩
        have hnot_fin : p ∉ (rest.filter (· ≤ q0)).toFinset := by
          simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
          exact fun h ↦ hp_not h.1
        simp only [hflt, Finset.sum_insert hnot_fin]
        push_cast at hI_p hN_p ihI ihN ⊢
        simp only [add_div, mul_div_assoc] at hI_p hN_p ihI ihN ⊢
        constructor <;> linarith [hI_p, hN_p, ihI, ihN]
      · rw [ite_eq_right hok] at hres
        simp at hres
    · rw [ite_eq_right hpq0] at hres
      have hflt : ((p :: rest).filter (· ≤ q0)).toFinset = (rest.filter (· ≤ q0)).toFinset := by
        ext r
        simp only [List.mem_toFinset, List.mem_filter, List.mem_cons, decide_eq_true_eq]
        constructor
        · rintro ⟨rfl | hr, hrq⟩
          · exact absurd hrq hpq0
          · exact ⟨hr, hrq⟩
        · rintro ⟨hr, hrq⟩
          exact ⟨Or.inr hr, hrq⟩
      rw [hflt]
      exact ih hrest_pr hrest_nd hrest_iff accI accN hres

def checkReg1Cand (logI_ub logN_lb : ℕ) : Bool :=
  checkLogGapCand 5 logI_ub logN_lb

private lemma checkReg1Cand_sound {N logI_ub logN_lb : ℕ} (hN0 : 0 < N)
    (hok : checkReg1Cand logI_ub logN_lb = true)
    (hI : Real.log (N.abundancyIndex : ℝ) ≤ (logI_ub : ℝ) / (scale1T : ℝ))
    (hN : (logN_lb : ℝ) / (scale1T : ℝ) ≤ Real.log (N : ℝ)) :
    N.robinQuotient < Real.exp Real.eulerMascheroniConstant :=
  checkLogGapCand_sound hN0 hok hI hN

abbrev Reg1State := ℕ × ℕ × ℕ × ℕ × ℕ

def reg1Step (hi n : ℕ) (st : Reg1State) : Option Reg1State :=
  let (s1, th, curB, lI460, lN460) := st
  if isPrimeFast n then
    let s1' := if 460 < n then s1 + logRatUb1T (n + 1) n 3 else s1
    let th' := if 460 < n then th + logNatLb1T n 5 else th
    if n ≤ curB then
      if checkReg1Cand (s1' + lI460) (th' + lN460) then
        some (s1', th', curB, lI460, lN460)
      else none
    else
      let B := if n < 500 then n else min ((n * 115) / 100) hi
      let Bp := nextPrimeIn B 80
      if 0 < Bp then
        match verifyBlock460 n Bp with
        | some (lI', lN') =>
          if checkReg1Cand (s1' + lI') (th' + lN') then
            some (s1', th', B, lI', lN')
          else none
        | none => none
      else none
  else
    some (s1, th, curB, lI460, lN460)

def checkReg1Chunk (lo hi s1 th : ℕ) : Option (ℕ × ℕ) :=
  match runRange (reg1Step hi) hi 14 lo (s1, th, lo - 1, 0, 0) with
  | some (outI, outN, _, _, _) => some (outI, outN)
  | none => none

private def sum460Ub (n : ℕ) : ℕ :=
  ∑ p ∈ (Nat.primesLE n).filter (460 < ·), logRatUb1T (p + 1) p 3

private def sum460Lb (n : ℕ) : ℕ :=
  ∑ p ∈ (Nat.primesLE n).filter (460 < ·), logNatLb1T p 5

private def BlockValid (n curB lI460 lN460 hi : ℕ) : Prop :=
  curB ≤ hi ∧
  ∀ N : ℕ, N.IsColossallyAbundant → 720720 ≤ N →
    n ≤ N.greatestPrimeFactor → N.greatestPrimeFactor ≤ curB →
    ∑ p ∈ (Nat.primesLE N.greatestPrimeFactor).filter (· ≤ 460),
        Real.log (((p ^ (N.factorization p + 1) - 1 : ℕ) : ℝ) /
          ((p ^ N.factorization p * (p - 1) : ℕ) : ℝ)) ≤
      (lI460 : ℝ) / (scale1T : ℝ) ∧
    (lN460 : ℝ) / (scale1T : ℝ) ≤
      ∑ p ∈ (Nat.primesLE N.greatestPrimeFactor).filter (· ≤ 460),
        (N.factorization p : ℝ) * Real.log (p : ℝ)

private def Reg1Inv (hi lo n : ℕ) (st : Reg1State) : Prop :=
  let (s1, th, curB, lI460, lN460) := st
  s1 = sum460Ub (n - 1) ∧ th = sum460Lb (n - 1) ∧
  BlockValid n curB lI460 lN460 hi ∧
  ∀ N : ℕ, N.IsColossallyAbundant → 720720 ≤ N →
    lo ≤ N.greatestPrimeFactor → N.greatestPrimeFactor < n →
    N.robinQuotient < Real.exp Real.eulerMascheroniConstant

private lemma reg1_at_prime_sound {N q lI lN s1' th' : ℕ}
    (hca : N.IsColossallyAbundant) (hN : 720720 ≤ N)
    (hq_eq : q = N.greatestPrimeFactor) (hq_100k : q ≤ 100000)
    (hcand : checkReg1Cand (s1' + lI) (th' + lN) = true)
    (hs1 : s1' = sum460Ub q) (hth : th' = sum460Lb q)
    (h460_I : ∑ p ∈ (Nat.primesLE q).filter (· ≤ 460),
        Real.log (((p ^ (N.factorization p + 1) - 1 : ℕ) : ℝ) /
          ((p ^ N.factorization p * (p - 1) : ℕ) : ℝ)) ≤ (lI : ℝ) / (scale1T : ℝ))
    (h460_N : (lN : ℝ) / (scale1T : ℝ) ≤
        ∑ p ∈ (Nat.primesLE q).filter (· ≤ 460),
          (N.factorization p : ℝ) * Real.log (p : ℝ)) :
    N.robinQuotient < Real.exp Real.eulerMascheroniConstant := by
  have hN0 : 0 < N := by omega
  have hN2 : 2 ≤ N := by omega
  have hpf : N.primeFactors = Nat.primesLE q := by
    rw [PaperLib.ArithmeticFunction.primeFactors_eq_primesLE_of_isColossallyAbundant hca hN2, ← hq_eq]
  have hlogI_eq : Real.log (N.abundancyIndex : ℝ) = ∑ p ∈ Nat.primesLE q,
      Real.log (((p ^ (N.factorization p + 1) - 1 : ℕ) : ℝ) /
        ((p ^ N.factorization p * (p - 1) : ℕ) : ℝ)) := by
    rw [Nat.cast_abundancyIndex_eq_abundancyEulerProd_mul hN0.ne',
      Nat.abundancyEulerProd_def, ← Finset.prod_mul_distrib, hpf, Real.log_prod]
    · refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hp_pr := (Nat.mem_primesLE.mp hp).2
      rw [euler_factor_real hp_pr]
    · intro p hp
      have hp_pr := (Nat.mem_primesLE.mp hp).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
      have hp_r : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pr.ne_zero
      have h1_lt : (1 : ℝ) < (p : ℝ) ^ (N.factorization p + 1) := one_lt_pow₀ (by linarith) (by omega)
      have hfac_pos : 0 < 1 - 1 / (p : ℝ) ^ (N.factorization p + 1) := by
        rw [sub_pos, div_lt_one (by positivity)]
        exact h1_lt
      exact mul_ne_zero (div_ne_zero hp_r (by linarith)) hfac_pos.ne'
  have hlogN_eq : Real.log (N : ℝ) =
      ∑ p ∈ Nat.primesLE q, (N.factorization p : ℝ) * Real.log (p : ℝ) := by
    have hprod : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
      (Nat.prod_factorization_pow_eq_self hN0.ne').symm
    conv_lhs => rw [hprod]
    rw [Nat.cast_prod, Real.log_prod]
    · simp_rw [Nat.cast_pow, Real.log_pow, hpf]
    · intro p hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      simp only [Nat.cast_pow]
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp_pr.ne_zero)
  have hsplit_not : ∀ g : ℕ → ℝ,
      ∑ p ∈ Nat.primesLE q, g p =
        ∑ p ∈ (Nat.primesLE q).filter (460 < ·), g p +
          ∑ p ∈ (Nat.primesLE q).filter (· ≤ 460), g p := fun g ↦ by
    have heq : (fun p ↦ ¬ 460 < p) = (fun p ↦ p ≤ 460) := funext fun p ↦ propext not_lt
    simpa only [heq] using (Finset.sum_filter_add_sum_filter_not (Nat.primesLE q) (460 < ·) g).symm
  have hhi_I : ∑ p ∈ (Nat.primesLE q).filter (460 < ·),
        Real.log (((p ^ (N.factorization p + 1) - 1 : ℕ) : ℝ) /
          ((p ^ N.factorization p * (p - 1) : ℕ) : ℝ)) ≤
      ((sum460Ub q : ℕ) : ℝ) / (scale1T : ℝ) := by
    unfold sum460Ub
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_mem := (Finset.mem_filter.mp hp).1
    have h460 : 460 < p := (Finset.mem_filter.mp hp).2
    have hp_pr := (Nat.mem_primesLE.mp hp_mem).2
    have ha1 : N.factorization p = 1 :=
      ca_factorization_eq_one_of_gt_460 hca hN2 (hq_eq ▸ hq_100k)
        (hq_eq ▸ hp_mem) h460
    rw [ha1, show p ^ (1 + 1) = p * p by ring, pow_one]
    have h1 : p * p - 1 = (p + 1) * (p - 1) := by
      have hp1 : 1 ≤ p := hp_pr.pos
      have hp_sq1 : 1 ≤ p * p := mul_pos hp_pr.pos hp_pr.pos
      zify [hp1, hp_sq1]
      ring
    have hrat_eq : ((p * p - 1 : ℕ) : ℝ) / ((p * (p - 1) : ℕ) : ℝ) =
        ((p + 1 : ℕ) : ℝ) / (p : ℝ) := by
      rw [h1, Nat.cast_mul, Nat.cast_mul]
      have hpm1 : ((p - 1 : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.sub_pos_of_lt hp_pr.one_lt).ne'
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pr.pos.ne'
      field_simp [hpm1, hp0]
    rw [← Nat.cast_mul, hrat_eq]
    have hp2 : 2 ≤ p := hp_pr.two_le
    exact le_logRatUb1T hp_pr.pos (by omega) (by omega) (by norm_num)
  have hhi_N : ((sum460Lb q : ℕ) : ℝ) / (scale1T : ℝ) ≤
      ∑ p ∈ (Nat.primesLE q).filter (460 < ·), (N.factorization p : ℝ) * Real.log (p : ℝ) := by
    unfold sum460Lb
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    have hp_mem := (Finset.mem_filter.mp hp).1
    have h460 : 460 < p := (Finset.mem_filter.mp hp).2
    have hp_pr := (Nat.mem_primesLE.mp hp_mem).2
    have ha1 : N.factorization p = 1 :=
      ca_factorization_eq_one_of_gt_460 hca hN2 (hq_eq ▸ hq_100k)
        (hq_eq ▸ hp_mem) h460
    rw [ha1, Nat.cast_one, one_mul]
    exact logNatLb1T_le hp_pr.pos
  have htot_I : Real.log (N.abundancyIndex : ℝ) ≤ ((s1' + lI : ℕ) : ℝ) / (scale1T : ℝ) := by
    rw [hlogI_eq, hsplit_not, hs1, Nat.cast_add, add_div]
    linarith
  have htot_N : ((th' + lN : ℕ) : ℝ) / (scale1T : ℝ) ≤ Real.log (N : ℝ) := by
    rw [hlogN_eq, hsplit_not, hth, Nat.cast_add, add_div]
    linarith
  exact checkReg1Cand_sound hN0 hcand htot_I htot_N

private lemma reg1Step_sound {lo hi : ℕ} (h17 : 17 ≤ lo) (hhi_le : hi ≤ 100000) :
    ∀ n st out, lo ≤ n → n ≤ hi → Reg1Inv hi lo n st → reg1Step hi n st = some out →
      Reg1Inv hi lo (n + 1) out := by
  intro n st out hlo_n hn_le hinv hres
  rcases st with ⟨s1, th, curB, lI460, lN460⟩
  rcases hinv with ⟨hs1, hth, hbv, hprev⟩
  unfold reg1Step at hres
  dsimp only at hres
  have hn_100k : n ≤ 100200 := by omega
  by_cases hnp : isPrimeFast n = true
  · rw [ite_eq_left hnp] at hres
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
    have hs1'_eq : (if 460 < n then s1 + logRatUb1T (n + 1) n 3 else s1) = sum460Ub n := by
      unfold sum460Ub
      rw [hprimes_ins]
      by_cases h460 : 460 < n
      · rw [ite_eq_left h460, Finset.filter_insert, ite_eq_left h460,
          Finset.sum_insert (fun h ↦ hn_not_mem (Finset.mem_filter.mp h).1),
          add_comm, hs1]
        rfl
      · rw [ite_eq_right h460, Finset.filter_insert, ite_eq_right h460]
        exact hs1
    have hth'_eq : (if 460 < n then th + logNatLb1T n 5 else th) = sum460Lb n := by
      unfold sum460Lb
      rw [hprimes_ins]
      by_cases h460 : 460 < n
      · rw [ite_eq_left h460, Finset.filter_insert, ite_eq_left h460,
          Finset.sum_insert (fun h ↦ hn_not_mem (Finset.mem_filter.mp h).1),
          add_comm, hth]
        rfl
      · rw [ite_eq_right h460, Finset.filter_insert, ite_eq_right h460]
        exact hth
    set s1' := if 460 < n then s1 + logRatUb1T (n + 1) n 3 else s1
    set th' := if 460 < n then th + logNatLb1T n 5 else th
    by_cases hnc : n ≤ curB
    · rw [ite_eq_left hnc] at hres
      by_cases hcand : checkReg1Cand (s1' + lI460) (th' + lN460) = true
      · rw [ite_eq_left hcand, Option.some.injEq] at hres
        subst hres
        refine ⟨by simpa using hs1'_eq, by simpa using hth'_eq,
          ⟨hbv.1, fun N hca hN hn1 hcur ↦ hbv.2 N hca hN (by omega) hcur⟩,
          fun N hca hN hloq hqlt ↦ ?_⟩
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hqlt) with hlt | hqn
        · exact hprev N hca hN hloq hlt
        · obtain ⟨hI460, hN460⟩ := hbv.2 N hca hN hqn.symm.le (hqn.trans_le hnc)
          rw [hqn] at hI460 hN460
          exact reg1_at_prime_sound hca hN hqn.symm (hqn ▸ (hn_le.trans hhi_le)) hcand
            hs1'_eq hth'_eq hI460 hN460
      · rw [ite_eq_right hcand] at hres; simp at hres
    · rw [ite_eq_right hnc] at hres
      set B := if n < 500 then n else min ((n * 115) / 100) hi
      set Bp := nextPrimeIn B 80
      have hB_ge : n ≤ B := by
        dsimp [B]
        split_ifs with h500
        · exact le_rfl
        · exact le_min (by omega) hn_le
      have hB_hi : B ≤ hi := by
        dsimp [B]
        split_ifs with h500
        · exact hn_le
        · exact min_le_right _ _
      by_cases hBp0 : 0 < Bp
      · rw [ite_eq_left hBp0] at hres
        cases hv : verifyBlock460 n Bp with
        | none => rw [hv] at hres; simp at hres
        | some p460 =>
          rw [hv] at hres; dsimp only at hres
          rcases p460 with ⟨lI', lN'⟩
          by_cases hcand : checkReg1Cand (s1' + lI') (th' + lN') = true
          · rw [ite_eq_left hcand, Option.some.injEq] at hres
            subst hres
            have hBp_next : Nat.nextPrime B = Bp :=
              nextPrimeIn_eq_nextPrime (by omega) (rfl : nextPrimeIn B 80 = Bp) hBp0
            have hBp_pr : Bp.Prime := hBp_next ▸ Nat.nextPrime_prime B
            have hbv_new : BlockValid n B lI' lN' hi := by
              refine ⟨hB_hi, fun N hca hN hnq hqB ↦ ?_⟩
              have hq'_Bp : Nat.nextPrime N.greatestPrimeFactor ≤ Bp :=
                (nextPrime_mono hqB).trans hBp_next.le
              have hiff : ∀ p ∈ primes460, p ≤ N.greatestPrimeFactor ↔ p ≤ n := by
                intro p hp
                have hp460 : p ≤ 460 := (primes460_spec p hp).2
                by_cases h500 : n < 500
                · have hBn : B = n := ite_eq_left h500
                  have hqn : N.greatestPrimeFactor = n := by omega
                  rw [hqn]
                · have hn500 : 500 ≤ n := by omega
                  have h1 : p ≤ n := by omega
                  have h2 : p ≤ N.greatestPrimeFactor := by omega
                  exact ⟨fun _ ↦ h1, fun _ ↦ h2⟩
              obtain ⟨hI_w, hN_w⟩ := verifyBlock460Loop_sound hca hN rfl hn_pr hBp_pr hnq hq'_Bp
                primes460 primes460_spec primes460_nodup hiff 0 0 hv
              have hfin_eq : (primes460.filter (· ≤ n)).toFinset =
                  (Nat.primesLE N.greatestPrimeFactor).filter (· ≤ 460) := by
                ext p
                simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter,
                  Nat.mem_primesLE, decide_eq_true_eq]
                constructor
                · rintro ⟨hp_mem, hpn⟩
                  exact ⟨⟨(hiff p hp_mem).mpr hpn, (primes460_spec p hp_mem).1⟩,
                    (primes460_spec p hp_mem).2⟩
                · rintro ⟨⟨hpq, hp_pr⟩, hp460⟩
                  have hp_mem : p ∈ primes460 :=
                    le_460_prime_mem p (List.mem_range.mpr (by omega)) hp_pr
                  exact ⟨hp_mem, (hiff p hp_mem).mp hpq⟩
              rw [hfin_eq] at hI_w hN_w
              simp only [Nat.cast_zero, zero_div, zero_add] at hI_w hN_w
              exact ⟨hI_w, hN_w⟩
            refine ⟨by simpa using hs1'_eq, by simpa using hth'_eq,
              ⟨hbv_new.1, fun N hca hN hn1 hqB ↦ hbv_new.2 N hca hN (by omega) hqB⟩,
              fun N hca hN hloq hqlt ↦ ?_⟩
            rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hqlt) with hlt | hqn
            · exact hprev N hca hN hloq hlt
            · obtain ⟨hI460, hN460⟩ := hbv_new.2 N hca hN hqn.symm.le (hqn.trans_le hB_ge)
              rw [hqn] at hI460 hN460
              exact reg1_at_prime_sound hca hN hqn.symm (hqn ▸ (hn_le.trans hhi_le)) hcand
                hs1'_eq hth'_eq hI460 hN460
          · rw [ite_eq_right hcand] at hres; simp at hres
      · rw [ite_eq_right hBp0] at hres; simp at hres
  · rw [ite_eq_right hnp, Option.some.injEq] at hres
    subst hres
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
    have hs1_next : s1 = sum460Ub n := by unfold sum460Ub; rw [hprimes_eq]; exact hs1
    have hth_next : th = sum460Lb n := by unfold sum460Lb; rw [hprimes_eq]; exact hth
    refine ⟨by simpa using hs1_next, by simpa using hth_next,
      ⟨hbv.1, fun N hca hN hn1 hcur ↦ hbv.2 N hca hN (by omega) hcur⟩,
      fun N hca hN hloq hqlt ↦ ?_⟩
    have hne : n ≠ N.greatestPrimeFactor := fun hqn ↦
      hn_np (hqn ▸ Nat.greatestPrimeFactor_prime (by omega))
    exact hprev N hca hN hloq (by omega)

private lemma checkReg1Chunk_sound (lo hi pred : ℕ) {s1 th outI outN : ℕ}
    (h17 : 17 ≤ lo) (hlo_hi : lo ≤ hi) (hhi : hi ≤ 100000) (hspan : hi < lo + 2 ^ 14)
    (hpred : pred = lo - 1) (hs1 : s1 = sum460Ub pred) (hth : th = sum460Lb pred)
    (hres : checkReg1Chunk lo hi s1 th = some (outI, outN)) :
    outI = sum460Ub hi ∧ outN = sum460Lb hi ∧
    ∀ N : ℕ, N.IsColossallyAbundant → 720720 ≤ N →
      lo ≤ N.greatestPrimeFactor → N.greatestPrimeFactor ≤ hi →
      N.robinQuotient < Real.exp Real.eulerMascheroniConstant := by
  unfold checkReg1Chunk at hres
  cases hrun : runRange (reg1Step hi) hi 14 lo (s1, th, lo - 1, 0, 0) with
  | none => rw [hrun] at hres; simp at hres
  | some st =>
    rw [hrun] at hres; dsimp only at hres
    rcases st with ⟨a, b, c, d, e⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at hres
    rcases hres with ⟨ha_eq, hb_eq⟩
    have hs1' : s1 = sum460Ub (lo - 1) := hpred ▸ hs1
    have hth' : th = sum460Lb (lo - 1) := hpred ▸ hth
    have hinv0 : Reg1Inv hi lo lo (s1, th, lo - 1, 0, 0) :=
      ⟨hs1', hth', ⟨by omega, fun N _ _ h1 h2 ↦ by omega⟩, fun N _ _ h1 h2 ↦ by omega⟩
    have hfin := runRange_sound (Reg1Inv hi lo) (reg1Step_sound h17 hhi)
      14 lo (s1, th, lo - 1, 0, 0) (a, b, c, d, e) le_rfl (by omega) hinv0 hrun
    have hm : min (hi + 1) (lo + 2 ^ 14) = hi + 1 := min_eq_left (by omega)
    rw [hm] at hfin
    rcases hfin with ⟨ha, hb, _, hfor⟩
    have hhi_sub : hi + 1 - 1 = hi := Nat.add_sub_cancel hi 1
    rw [hhi_sub] at ha hb
    rw [← ha_eq, ← hb_eq]
    refine ⟨ha, hb, fun N hca hN hq1 hq2 ↦ hfor N hca hN hq1 (Nat.lt_succ_of_le hq2)⟩

private theorem sum460_16_eq : sum460Ub 16 = 0 ∧ sum460Lb 16 = 0 := by
  have hle : (Nat.primesLE 16).filter (460 < ·) = ∅ := by
    ext p; simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.notMem_empty, iff_false]; omega
  simp [sum460Ub, sum460Lb, hle]

private theorem reg1Chunk1_ok :
    checkReg1Chunk 17 10000 0 0 = some (400855551809, 9464623281424026) := by decide +kernel
private theorem reg1Chunk2_ok :
    checkReg1Chunk 10001 20000 400855551809 9464623281424026 =
      some (472727238024, 19373941416018955) := by decide +kernel
private theorem reg1Chunk3_ok :
    checkReg1Chunk 20001 30000 472727238024 19373941416018955 =
      some (512697125648, 29318973497090806) := by decide +kernel
private theorem reg1Chunk4_ok :
    checkReg1Chunk 30001 40000 512697125648 29318973497090806 =
      some (540285292225, 39338345010672425) := by decide +kernel
private theorem reg1Chunk5_ok :
    checkReg1Chunk 40001 50000 540285292225 39338345010672425 =
      some (561041877140, 49300649988699627) := by decide +kernel
private theorem reg1Chunk6_ok :
    checkReg1Chunk 50001 60000 561041877140 49300649988699627 =
      some (577882756930, 59385206802555028) := by decide +kernel
private theorem reg1Chunk7_ok :
    checkReg1Chunk 60001 70000 577882756930 59385206802555028 =
      some (591423216456, 69114043534938697) := by decide +kernel
private theorem reg1Chunk8_ok :
    checkReg1Chunk 70001 80000 591423216456 69114043534938697 =
      some (603477355811, 79237833128974170) := by decide +kernel
private theorem reg1Chunk9_ok :
    checkReg1Chunk 80001 90000 603477355811 79237833128974170 =
      some (613798170035, 89180029836922947) := by decide +kernel
private theorem reg1Chunk10_ok :
    checkReg1Chunk 90001 100000 613798170035 89180029836922947 =
      some (623063306324, 99254020477026122) := by decide +kernel

/-- **Regime 1 (unconditional)**: every CA number `N ≥ 720720` with
`17 ≤ N.greatestPrimeFactor ≤ 100000` satisfies `N.robinQuotient < Real.exp γ`. -/
theorem robinQuotient_lt_exp_gamma_of_regime1 {N : ℕ} (hca : N.IsColossallyAbundant)
    (hN : 720720 ≤ N) (hq1 : 17 ≤ N.greatestPrimeFactor) (hq2 : N.greatestPrimeFactor ≤ 100000) :
    N.robinQuotient < Real.exp Real.eulerMascheroniConstant := by
  have c1 := checkReg1Chunk_sound 17 10000 16 (by omega) (by omega) (by omega) (by omega)
    rfl sum460_16_eq.1.symm sum460_16_eq.2.symm reg1Chunk1_ok
  have c2 := checkReg1Chunk_sound 10001 20000 10000 (by omega) (by omega) (by omega) (by omega)
    rfl c1.1 c1.2.1 reg1Chunk2_ok
  have c3 := checkReg1Chunk_sound 20001 30000 20000 (by omega) (by omega) (by omega) (by omega)
    rfl c2.1 c2.2.1 reg1Chunk3_ok
  have c4 := checkReg1Chunk_sound 30001 40000 30000 (by omega) (by omega) (by omega) (by omega)
    rfl c3.1 c3.2.1 reg1Chunk4_ok
  have c5 := checkReg1Chunk_sound 40001 50000 40000 (by omega) (by omega) (by omega) (by omega)
    rfl c4.1 c4.2.1 reg1Chunk5_ok
  have c6 := checkReg1Chunk_sound 50001 60000 50000 (by omega) (by omega) (by omega) (by omega)
    rfl c5.1 c5.2.1 reg1Chunk6_ok
  have c7 := checkReg1Chunk_sound 60001 70000 60000 (by omega) (by omega) (by omega) (by omega)
    rfl c6.1 c6.2.1 reg1Chunk7_ok
  have c8 := checkReg1Chunk_sound 70001 80000 70000 (by omega) (by omega) (by omega) (by omega)
    rfl c7.1 c7.2.1 reg1Chunk8_ok
  have c9 := checkReg1Chunk_sound 80001 90000 80000 (by omega) (by omega) (by omega) (by omega)
    rfl c8.1 c8.2.1 reg1Chunk9_ok
  have c10 := checkReg1Chunk_sound 90001 100000 90000 (by omega) (by omega) (by omega) (by omega)
    rfl c9.1 c9.2.1 reg1Chunk10_ok
  set q := N.greatestPrimeFactor
  by_cases h10 : q ≤ 10000
  · exact c1.2.2 N hca hN hq1 h10
  by_cases h20 : q ≤ 20000
  · exact c2.2.2 N hca hN (by omega) h20
  by_cases h30 : q ≤ 30000
  · exact c3.2.2 N hca hN (by omega) h30
  by_cases h40 : q ≤ 40000
  · exact c4.2.2 N hca hN (by omega) h40
  by_cases h50 : q ≤ 50000
  · exact c5.2.2 N hca hN (by omega) h50
  by_cases h60 : q ≤ 60000
  · exact c6.2.2 N hca hN (by omega) h60
  by_cases h70 : q ≤ 70000
  · exact c7.2.2 N hca hN (by omega) h70
  by_cases h80 : q ≤ 80000
  · exact c8.2.2 N hca hN (by omega) h80
  by_cases h90 : q ≤ 90000
  · exact c9.2.2 N hca hN (by omega) h90
  exact c10.2.2 N hca hN (by omega) hq2

end MathPapers.RobinLagariasDivisorBounds
