module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.Chebyshev
public import PaperLib.NumberTheory.ArithmeticFunction.RamanujanCAStructure
public import PaperLib.NumberTheory.ColossallyAbundant.Basic
public import PaperLib.NumberTheory.ColossallyAbundant.RobinClasses
public import PaperLib.NumberTheory.ColossallyAbundant.TiedPrimeBridge
public import RobinLagariasDivisorBounds.ExplicitPsi1Mertens
public import TauCeti.NumberTheory.Mertens

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Structural Properties of Colossally Abundant Numbers and the $\psi$-Miracle Identity

This module derives unconditional prime exponent bounds and an RH-dependent identity for
colossally abundant (CA) numbers $N \ge 720720$ with largest prime factor $q = N.\mathrm{greatestPrimeFactor}$:

1. `thirteen_le_greatestPrimeFactor_of_ca_ge_720720`: every CA number $N \ge 720720$ has $q \ge 13$.
2. `ca_factorization_ge_log` & `psi_le_log_of_ca`: every prime $p \le q$ has $v_p(N) \ge \lfloor \log_p q \rfloor$,
   hence $\psi(q) \le \log N$ unconditionally.
3. `ca_factorization_eq_one_of_gt_sqrt_two` & `ca_factorization_le_two_of_gt_cbrt_three`: sharp exponent
   cutoffs in terms of $q' = \mathrm{nextPrime}(q)$.
4. `ca_miracle_identity`: exact CA–Chebyshev decomposition under RH using `TauCeti`'s weighted von Mangoldt
   identity (`∑ Λ(n)/(n log n)`), completely avoiding `ψ - θ`, `∑_{p > q} d_p`, and `P(2)`.
5. `caMiracleTerm_nonpos` & `caMiracleTerm_le_of_eq_one`: uniform nonpositivity and explicit
   Range-A negative contribution `-(1/2 - 1/(3(p - 1))) / p²` for $p \in (y_2^+, q]$.
-/

open Filter Finset Real
open scoped ArithmeticFunction.vonMangoldt

public section

namespace MathPapers.RobinLagariasDivisorBounds

/-! ### 1. Lower and Upper Critical-Parameter Bounds & $q \ge 13$ for CA $N \ge 720720$ -/

/-- Lower bound `((p + 1) * log p)⁻¹ ≤ caCriticalParam p 1` for every prime `p`. -/
theorem inv_succ_mul_log_le_caCriticalParam_one {p : ℕ} (hp : p.Prime) :
    1 / (((p : ℝ) + 1) * Real.log (p : ℝ)) ≤ Nat.caCriticalParam p 1 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  rw [Nat.caCriticalParam_one hp]
  have hinv_pos : (0 : ℝ) < 1 / (p : ℝ) := by positivity
  have hlog1p : (1 / ((p : ℝ) + 1)) ≤ Real.log (1 + 1 / (p : ℝ)) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by positivity : 0 < 1 + 1 / (p : ℝ)))
    rw [Real.log_inv] at h
    have hsub : (1 + 1 / (p : ℝ))⁻¹ - 1 = -(1 / ((p : ℝ) + 1)) := by
      field_simp [hp0.ne', (by linarith : (p : ℝ) + 1 ≠ 0)]
      ring
    linarith
  calc 1 / (((p : ℝ) + 1) * Real.log (p : ℝ))
      = (1 / ((p : ℝ) + 1)) / Real.log (p : ℝ) := (div_div _ _ _).symm
    _ ≤ Real.log (1 + 1 / (p : ℝ)) / Real.log (p : ℝ) :=
      div_le_div_of_nonneg_right hlog1p hlogp.le

/-- Upper bound `caCriticalParam p a ≤ (p^a * log p)⁻¹` for every prime `p` and `a ≥ 1`. -/
theorem caCriticalParam_le_inv_pow_mul_log {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    Nat.caCriticalParam p a ≤ 1 / ((p : ℝ) ^ a * Real.log (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hpa_gt1 : (1 : ℝ) < (p : ℝ) ^ a := one_lt_pow₀ (by linarith) (by omega)
  have hden_pos : 0 < (p : ℝ) * ((p : ℝ) ^ a - 1) := mul_pos hp0 (sub_pos.mpr hpa_gt1)
  have hsub_pos : 0 < (p : ℝ) ^ (a + 1) - (p : ℝ) := by
    rw [pow_succ']
    nlinarith
  have hratio : ((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ)) =
      1 + ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ a - 1)) := by
    have h1 : (p : ℝ) ^ (a + 1) - (p : ℝ) = (p : ℝ) * ((p : ℝ) ^ a - 1) := by rw [pow_succ']; ring
    rw [h1]
    field_simp [hden_pos.ne']
    rw [pow_succ']
    ring
  have hfrac_le : ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ a - 1)) ≤ 1 / (p : ℝ) ^ a := by
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    have : ((p : ℝ) - 1) * (p : ℝ) ^ a ≤ (p : ℝ) * ((p : ℝ) ^ a - 1) := by
      have hp_pow_ge : (p : ℝ) ≤ (p : ℝ) ^ a := le_self_pow₀ (by linarith) (by omega)
      nlinarith
    linarith
  have hlog_le : Real.log (((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ))) ≤
      1 / (p : ℝ) ^ a := by
    rw [hratio]
    have hu_nn : 0 ≤ ((p : ℝ) - 1) / ((p : ℝ) * ((p : ℝ) ^ a - 1)) := by
      exact div_nonneg (by linarith) hden_pos.le
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  rw [Nat.caCriticalParam_def]
  calc Real.log (((p : ℝ) ^ (a + 1) - 1) / ((p : ℝ) ^ (a + 1) - (p : ℝ))) / Real.log (p : ℝ)
      ≤ (1 / (p : ℝ) ^ a) / Real.log (p : ℝ) := div_le_div_of_nonneg_right hlog_le hlogp.le
    _ = 1 / ((p : ℝ) ^ a * Real.log (p : ℝ)) := by rw [div_div]

private lemma primeFactors_nonempty_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    n.primeFactors.Nonempty := by
  obtain ⟨p, hp, hdp⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hdp, by omega⟩⟩

/-- Every colossally abundant number `N ≥ 720720` has `13 ≤ N.greatestPrimeFactor`. -/
theorem thirteen_le_greatestPrimeFactor_of_ca_ge_720720 {N : ℕ}
    (hca : N.IsColossallyAbundant) (hN : 720720 ≤ N) :
    13 ≤ N.greatestPrimeFactor := by
  have hN2 : 2 ≤ N := by omega
  obtain ⟨ε, _, hεN⟩ := hca
  have h13_dvd : 13 ∣ N := by
    rcases lt_or_eq_of_le hN with hlt | rfl
    · have hε_lt : ε < 1 / 40 := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · have heq := Nat.eq_720720_of_isColossallyAbundantAt hεN
          omega
        · have hle := Nat.le_of_isColossallyAbundantAt_lt hgt Nat.isColossallyAbundantAt_720720 hεN
          omega
      -- At `p = 13`, `caCriticalParam 13 1 > 1/40 > ε`, forcing `1 ≤ N.factorization 13`!
      have h13_gt : (1 / 40 : ℝ) < Nat.caCriticalParam 13 1 := by
        have hinv := inv_succ_mul_log_le_caCriticalParam_one (p := 13) (by decide)
        have hlog13 : Real.log (13 : ℝ) < (28 / 10 : ℝ) := by
          have h13_lt : (13 : ℝ) < (2 : ℝ) ^ 4 := by norm_num
          have h4 := Real.log_lt_log (by positivity) h13_lt
          rw [Real.log_pow] at h4
          norm_num at h4
          linarith [Real.log_two_lt_d9]
        have hpos : (1 / 40 : ℝ) < 1 / (((13 : ℝ) + 1) * Real.log (13 : ℝ)) := by
          rw [lt_div_iff₀ (by positivity)]
          linarith
        linarith
      by_contra hndvd
      have hfac0 : N.factorization 13 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hndvd
      have hloc := ((Nat.isColossallyAbundantAt_iff_factorization hεN.pos).mp hεN 13 (by decide)).2
      rw [hfac0, zero_add] at hloc
      linarith
    · decide
  have h13_mem : 13 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13_dvd, by omega⟩
  exact Nat.le_greatestPrimeFactor_of_mem_primeFactors h13_mem

/-! ### 2. Exponent Comparison $v_p(N) \ge \lfloor \log_p q \rfloor$ and Cutoff Bounds -/

/-- For every CA number `N ≥ 2` and every prime `p ≤ q = N.greatestPrimeFactor`,
`Nat.log p q ≤ N.factorization p`. -/
theorem ca_factorization_ge_log {N : ℕ} (hca : N.IsColossallyAbundant) (hN2 : 2 ≤ N)
    {p : ℕ} (hp : p ∈ Nat.primesLE N.greatestPrimeFactor) :
    Nat.log p N.greatestPrimeFactor ≤ N.factorization p := by
  set q := N.greatestPrimeFactor
  have hq_mem : q ∈ N.primeFactors := Nat.greatestPrimeFactor_mem_primeFactors hN2
  have hq_pr : q.Prime := Nat.greatestPrimeFactor_prime hN2
  have hq_pos_fac : 1 ≤ N.factorization q :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization N ▸ hq_mem))
  have hp_mem : p ∈ N.primeFactors := by
    rw [PaperLib.ArithmeticFunction.primeFactors_eq_primesLE_of_isColossallyAbundant hca hN2]
    exact hp
  have hp_pos_fac : 1 ≤ N.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization N ▸ hp_mem))
  rw [Nat.mem_primesLE] at hp
  obtain ⟨hpq, hp_pr⟩ := hp
  set b := Nat.log p q
  have hb1 : 1 ≤ b := Nat.log_pos hp_pr.one_lt hpq
  by_cases hb : b = 1
  · rw [hb]; exact hp_pos_fac
  · have hb2 : 2 ≤ b := by omega
    obtain ⟨ε, _, hεN⟩ := hca
    have hq_ca : ε ≤ Nat.caCriticalParam q (N.factorization q) :=
      ((Nat.isColossallyAbundantAt_iff_factorization hεN.pos).mp hεN q hq_pr).1 hq_pos_fac
    have hq_ub : Nat.caCriticalParam q (N.factorization q) < 1 / ((q : ℝ) * Real.log (q : ℝ)) := by
      have h1 : Nat.caCriticalParam q (N.factorization q) ≤ Nat.caCriticalParam q 1 := by
        rcases eq_or_lt_of_le hq_pos_fac with h | h
        · rw [← h]
        · exact (Nat.caCriticalParam_strictAnti_right hq_pr le_rfl h).le
      exact h1.trans_lt (Nat.caCriticalParam_one_lt_inv_mul_log hq_pr)
    by_contra hlt
    push Not at hlt
    have hap1 : N.factorization p + 1 ≤ b := hlt
    have hp_ca : Nat.caCriticalParam p (N.factorization p + 1) ≤ ε :=
      ((Nat.isColossallyAbundantAt_iff_factorization hεN.pos).mp hεN p hp_pr).2
    have hb_le : Nat.caCriticalParam p b ≤ Nat.caCriticalParam p (N.factorization p + 1) := by
      rcases eq_or_lt_of_le hap1 with h | h
      · rw [h]
      · exact (Nat.caCriticalParam_strictAnti_right hp_pr (by omega) h).le
    have hq_pos_nat : 0 < q := hp_pr.pos.trans_le hpq
    have hpb_nat : p ^ b ≤ q := Nat.pow_log_le_self p hq_pos_nat.ne'
    have hpb_r : (p : ℝ) ^ b ≤ (q : ℝ) := by exact_mod_cast hpb_nat
    have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp_pr.pos
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_pr.one_lt)
    have hlog_cmp : 2 * Real.log (p : ℝ) ≤ Real.log (q : ℝ) := by
      have hp2_nat : p ^ 2 ≤ p ^ b := Nat.pow_le_pow_right hp_pr.pos hb2
      have hlog_pow := Real.log_le_log (by positivity : (0 : ℝ) < (p : ℝ) ^ 2)
        (by exact_mod_cast hp2_nat.trans hpb_nat : (p : ℝ) ^ 2 ≤ (q : ℝ))
      rwa [Real.log_pow, Nat.cast_ofNat] at hlog_pow
    have hden_le : 2 * (p : ℝ) ^ b * Real.log (p : ℝ) ≤ (q : ℝ) * Real.log (q : ℝ) := by
      have hq_pos : 0 < (q : ℝ) := by exact_mod_cast hq_pos_nat
      have hpb_pos : 0 < (p : ℝ) ^ b := by positivity
      calc 2 * (p : ℝ) ^ b * Real.log (p : ℝ)
          = (p : ℝ) ^ b * (2 * Real.log (p : ℝ)) := by ring
        _ ≤ (q : ℝ) * Real.log (q : ℝ) :=
          mul_le_mul hpb_r hlog_cmp (by positivity) hq_pos.le
    have hinv_le : 1 / ((q : ℝ) * Real.log (q : ℝ)) ≤
        1 / (2 * (p : ℝ) ^ b * Real.log (p : ℝ)) :=
      one_div_le_one_div_of_le (mul_pos (mul_pos zero_lt_two (pow_pos hp_pos b)) hlogp_pos) hden_le
    have hlow := PaperLib.ArithmeticFunction.inv_two_mul_pow_mul_log_le_caCriticalParam hp_pr (by omega : 1 ≤ b)
    linarith

/-- Unconditionally, `Chebyshev.psi q ≤ Real.log N` for every CA number `N ≥ 2`. -/
theorem psi_le_log_of_ca {N : ℕ} (hca : N.IsColossallyAbundant) (hN2 : 2 ≤ N) :
    Chebyshev.psi (N.greatestPrimeFactor : ℝ) ≤ Real.log (N : ℝ) := by
  set q := N.greatestPrimeFactor
  have hlogN : Real.log (N : ℝ) =
      ∑ p ∈ Nat.primesLE q, (N.factorization p : ℝ) * Real.log (p : ℝ) := by
    have hN0 : N ≠ 0 := by omega
    have hprod : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
      (Nat.prod_factorization_pow_eq_self hN0).symm
    conv_lhs => rw [hprod]
    rw [Nat.cast_prod, Real.log_prod]
    · simp_rw [Nat.cast_pow, Real.log_pow]
      rw [PaperLib.ArithmeticFunction.primeFactors_eq_primesLE_of_isColossallyAbundant hca hN2]
    · intro p hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      simp only [Nat.cast_pow]
      exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp_pr.ne_zero)
  have hψq : Chebyshev.psi (q : ℝ) =
      ∑ p ∈ Nat.primesLE q, (Nat.log p q : ℝ) * Real.log (p : ℝ) :=
    Chebyshev.psi_eq_sum_mul_log_prime q
  rw [hψq, hlogN]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hp_mem := Nat.mem_primesLE.mp hp
  have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_mem.2.one_lt.le)
  have hfac : (Nat.log p q : ℝ) ≤ (N.factorization p : ℝ) := by
    exact_mod_cast ca_factorization_ge_log hca hN2 hp
  exact mul_le_mul_of_nonneg_right hfac hlogp_nn

private lemma caCriticalParam_ge_nextPrime_one {ε : ℝ} {N : ℕ}
    (hca : Nat.IsColossallyAbundantAt ε N) (_hN2 : 2 ≤ N) :
    Nat.caCriticalParam (Nat.nextPrime N.greatestPrimeFactor) 1 ≤ ε := by
  set q' := Nat.nextPrime N.greatestPrimeFactor
  have hq'_pr : q'.Prime := Nat.nextPrime_prime N.greatestPrimeFactor
  have hq'_gt : N.greatestPrimeFactor < q' := Nat.lt_nextPrime N.greatestPrimeFactor
  have hq'_not : q' ∉ N.primeFactors := fun hmem ↦
    (Nat.le_greatestPrimeFactor_of_mem_primeFactors hmem).not_gt hq'_gt
  have hq'_fac : N.factorization q' = 0 :=
    Finsupp.notMem_support_iff.mp (Nat.support_factorization N ▸ hq'_not)
  have hloc := ((Nat.isColossallyAbundantAt_iff_factorization hca.pos).mp hca q' hq'_pr).2
  rwa [hq'_fac, zero_add] at hloc

/-- Any CA number `N ≥ 2` and prime `p ≤ q` with `√(2 * (q' + 1)) < p` has `v_p(N) = 1`. -/
theorem ca_factorization_eq_one_of_gt_sqrt_two {N : ℕ} (hca : N.IsColossallyAbundant)
    (hN2 : 2 ≤ N) {p : ℕ} (hp : p ∈ Nat.primesLE N.greatestPrimeFactor)
    (hgt : Real.sqrt (2 * ((Nat.nextPrime N.greatestPrimeFactor : ℝ) + 1)) < (p : ℝ)) :
    N.factorization p = 1 := by
  set q := N.greatestPrimeFactor
  set q' := Nat.nextPrime q
  obtain ⟨ε, _, hεN⟩ := id hca
  have hq'_pr : q'.Prime := Nat.nextPrime_prime q
  have hq'_ge2 : (2 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'_pr.two_le
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := by linarith
  have hlogq'_pos : 0 < Real.log (q' : ℝ) := Real.log_pos (by linarith)
  have hp_mem : p ∈ N.primeFactors := by
    rw [PaperLib.ArithmeticFunction.primeFactors_eq_primesLE_of_isColossallyAbundant hca hN2]
    exact hp
  have hp_pos : 1 ≤ N.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization N ▸ hp_mem))
  have hp_pr := (Nat.mem_primesLE.mp hp).2
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_pr.one_lt)
  by_contra hne1
  have ha2 : 2 ≤ N.factorization p := by omega
  have hε_lb : 1 / (((q' : ℝ) + 1) * Real.log (q' : ℝ)) ≤ ε :=
    (inv_succ_mul_log_le_caCriticalParam_one hq'_pr).trans (caCriticalParam_ge_nextPrime_one hεN hN2)
  have hε_ub : ε ≤ 1 / ((p : ℝ) ^ 2 * Real.log (p : ℝ)) := by
    have h1 := ((Nat.isColossallyAbundantAt_iff_factorization hεN.pos).mp hεN p hp_pr).1 hp_pos
    have h2 : Nat.caCriticalParam p (N.factorization p) ≤ Nat.caCriticalParam p 2 := by
      rcases eq_or_lt_of_le ha2 with h | h
      · rw [← h]
      · exact (Nat.caCriticalParam_strictAnti_right hp_pr (by norm_num) h).le
    exact h1.trans (h2.trans (caCriticalParam_le_inv_pow_mul_log hp_pr (by norm_num)))
  have hle_den : (p : ℝ) ^ 2 * Real.log (p : ℝ) ≤ ((q' : ℝ) + 1) * Real.log (q' : ℝ) := by
    have := hε_lb.trans hε_ub
    rwa [one_div_le_one_div (by positivity) (by positivity)] at this
  have hp2_gt : 2 * ((q' : ℝ) + 1) < (p : ℝ) ^ 2 := by
    have hsq : Real.sqrt (2 * ((q' : ℝ) + 1)) ^ 2 = 2 * ((q' : ℝ) + 1) :=
      Real.sq_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (2 * ((q' : ℝ) + 1))]
  have hlog_gt : Real.log (q' : ℝ) < 2 * Real.log (p : ℝ) := by
    have hq'_lt_p2 : (q' : ℝ) < (p : ℝ) ^ 2 := by linarith
    have h := Real.log_lt_log hq'_pos hq'_lt_p2
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hmul_gt : ((q' : ℝ) + 1) * Real.log (q' : ℝ) < (p : ℝ) ^ 2 * Real.log (p : ℝ) := by
    have h1 : 2 * ((q' : ℝ) + 1) * (1 / 2 * Real.log (q' : ℝ)) < (p : ℝ) ^ 2 * Real.log (p : ℝ) :=
      mul_lt_mul' hp2_gt.le (by linarith) (by positivity) (by positivity)
    linarith
  linarith

/-- Any CA number `N ≥ 2` and prime `p ≤ q` with `(3 * (q' + 1))^(1/3) < p` has `v_p(N) ≤ 2`. -/
theorem ca_factorization_le_two_of_gt_cbrt_three {N : ℕ} (hca : N.IsColossallyAbundant)
    (hN2 : 2 ≤ N) {p : ℕ} (hp : p ∈ Nat.primesLE N.greatestPrimeFactor)
    (hgt : (3 * ((Nat.nextPrime N.greatestPrimeFactor : ℝ) + 1)) ^ ((1 : ℝ) / 3) < (p : ℝ)) :
    N.factorization p ≤ 2 := by
  set q := N.greatestPrimeFactor
  set q' := Nat.nextPrime q
  obtain ⟨ε, _, hεN⟩ := hca
  have hq'_pr : q'.Prime := Nat.nextPrime_prime q
  have hq'_ge2 : (2 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'_pr.two_le
  have hq'_pos : (0 : ℝ) < (q' : ℝ) := by linarith
  have hlogq'_pos : 0 < Real.log (q' : ℝ) := Real.log_pos (by linarith)
  have hp_pr := (Nat.mem_primesLE.mp hp).2
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_pr.one_lt)
  by_contra hlt
  push Not at hlt
  have ha3 : 3 ≤ N.factorization p := hlt
  have hp_pos_fac : 1 ≤ N.factorization p := by omega
  have hε_lb : 1 / (((q' : ℝ) + 1) * Real.log (q' : ℝ)) ≤ ε :=
    (inv_succ_mul_log_le_caCriticalParam_one hq'_pr).trans (caCriticalParam_ge_nextPrime_one hεN hN2)
  have hε_ub : ε ≤ 1 / ((p : ℝ) ^ 3 * Real.log (p : ℝ)) := by
    have h1 := ((Nat.isColossallyAbundantAt_iff_factorization hεN.pos).mp hεN p hp_pr).1 hp_pos_fac
    have h2 : Nat.caCriticalParam p (N.factorization p) ≤ Nat.caCriticalParam p 3 := by
      rcases eq_or_lt_of_le ha3 with h | h
      · rw [← h]
      · exact (Nat.caCriticalParam_strictAnti_right hp_pr (by norm_num) h).le
    exact h1.trans (h2.trans (caCriticalParam_le_inv_pow_mul_log hp_pr (by norm_num)))
  have hle_den : (p : ℝ) ^ 3 * Real.log (p : ℝ) ≤ ((q' : ℝ) + 1) * Real.log (q' : ℝ) := by
    have := hε_lb.trans hε_ub
    rwa [one_div_le_one_div (by positivity) (by positivity)] at this
  have hp3_gt : 3 * ((q' : ℝ) + 1) < (p : ℝ) ^ 3 := by
    have hpow := Real.rpow_lt_rpow (by positivity) hgt (by norm_num : (0 : ℝ) < 3)
    rw [← Real.rpow_mul (by positivity), show ((1 : ℝ) / 3) * 3 = 1 by norm_num,
      Real.rpow_one, show (p : ℝ) ^ (3 : ℝ) = (p : ℝ) ^ (3 : ℕ) from by norm_cast] at hpow
    exact hpow
  have hlog_gt : Real.log (q' : ℝ) < 3 * Real.log (p : ℝ) := by
    have h := Real.log_lt_log hq'_pos (by linarith : (q' : ℝ) < (p : ℝ) ^ 3)
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hmul_gt : ((q' : ℝ) + 1) * Real.log (q' : ℝ) < (p : ℝ) ^ 3 * Real.log (p : ℝ) := by
    have h1 : 3 * ((q' : ℝ) + 1) * (1 / 3 * Real.log (q' : ℝ)) < (p : ℝ) ^ 3 * Real.log (p : ℝ) :=
      mul_lt_mul' hp3_gt.le (by linarith) (by positivity) (by positivity)
    linarith
  linarith

/-! ### 3. The Exact CA–Chebyshev $\psi$-Miracle Identity -/

/-- Primewise miracle term `M(p)` for a CA number `N` and prime `p ≤ q = N.greatestPrimeFactor`. -/
noncomputable def caMiracleTerm (N p : ℕ) : ℝ :=
  -((N.factorization p : ℝ) - (p.log N.greatestPrimeFactor : ℝ)) * Real.log (p : ℝ) /
      ((N.greatestPrimeFactor : ℝ) * Real.log (N.greatestPrimeFactor : ℝ)) +
    ((-Real.log (1 - (p : ℝ)⁻¹) -
        ∑ k ∈ Finset.Icc 1 (p.log N.greatestPrimeFactor), 1 / ((k : ℝ) * (p : ℝ) ^ k)) -
      (-Real.log (1 - ((p : ℝ) ^ (N.factorization p + 1))⁻¹)))

/-- Exact CA–Chebyshev $\psi$-miracle identity relating `log I(N) - γ - log log log N` to
the concavity discrepancy, `-mertensPsiTail q`, and `∑_{p ≤ q} caMiracleTerm N p`. -/
theorem ca_miracle_identity (hRH : RiemannHypothesis) {N : ℕ}
    (hca : N.IsColossallyAbundant) (hN : 720720 ≤ N) :
    Real.log (N.abundancyIndex : ℝ) - Real.eulerMascheroniConstant -
        Real.log (Real.log (Real.log (N : ℝ))) =
      ((Real.log (N : ℝ) - (N.greatestPrimeFactor : ℝ)) /
          ((N.greatestPrimeFactor : ℝ) * Real.log (N.greatestPrimeFactor : ℝ)) -
        (Real.log (Real.log (Real.log (N : ℝ))) -
          Real.log (Real.log (N.greatestPrimeFactor : ℝ)))) -
      mertensPsiTail (N.greatestPrimeFactor : ℝ) +
      ∑ p ∈ Nat.primesLE N.greatestPrimeFactor, caMiracleTerm N p := by
  have hN2 : 2 ≤ N := by omega
  set q := N.greatestPrimeFactor
  have hq13 : 13 ≤ q := thirteen_le_greatestPrimeFactor_of_ca_ge_720720 hca hN
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 2 ≤ q)
  have hq_pos : 0 < (q : ℝ) := by linarith
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by linarith)
  have hqm_ne : (q : ℝ) * Real.log (q : ℝ) ≠ 0 := (mul_pos hq_pos hlogq_pos).ne'
  have hca_log := PaperLib.ArithmeticFunction.ca_log_abundancyIndex_eq hca hN2
  have hmert_eq := sum_vonMangoldt_sub_log_log_sub_gamma_eq hRH hq2
  rw [Nat.floor_natCast] at hmert_eq
  have htau := TauCeti.sum_Icc_vonMangoldt_div_mul_log_eq q
  rw [htau] at hmert_eq
  have hL_sub_psi : Real.log (N : ℝ) - Chebyshev.psi (q : ℝ) =
      ∑ p ∈ Nat.primesLE q, ((N.factorization p : ℝ) - (p.log q : ℝ)) * Real.log (p : ℝ) := by
    have hlogN : Real.log (N : ℝ) =
        ∑ p ∈ Nat.primesLE q, (N.factorization p : ℝ) * Real.log (p : ℝ) := by
      have hN0 : N ≠ 0 := by omega
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN0]
      dsimp only [Finsupp.prod]
      rw [Nat.support_factorization, Nat.cast_prod, Real.log_prod]
      · simp_rw [Nat.cast_pow, Real.log_pow]
        rw [PaperLib.ArithmeticFunction.primeFactors_eq_primesLE_of_isColossallyAbundant hca hN2]
      · intro p hp
        simp only [Nat.cast_pow]
        exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
    rw [hlogN, Chebyshev.psi_eq_sum_mul_log_prime q, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  have hpsi_split : (Chebyshev.psi (q : ℝ) - (q : ℝ)) / ((q : ℝ) * Real.log (q : ℝ)) =
      (Real.log (N : ℝ) - (q : ℝ)) / ((q : ℝ) * Real.log (q : ℝ)) -
        ∑ p ∈ Nat.primesLE q,
          ((N.factorization p : ℝ) - (p.log q : ℝ)) * Real.log (p : ℝ) /
            ((q : ℝ) * Real.log (q : ℝ)) := by
    rw [← Finset.sum_div, ← hL_sub_psi]
    field_simp [hqm_ne]
    ring
  have hmir_sum : ∑ p ∈ Nat.primesLE q, caMiracleTerm N p =
      -(∑ p ∈ Nat.primesLE q, ((N.factorization p : ℝ) - (p.log q : ℝ)) * Real.log (p : ℝ) /
          ((q : ℝ) * Real.log (q : ℝ))) +
        ((∑ p ∈ Nat.primesLE q, -Real.log (1 - (p : ℝ)⁻¹)) -
          (∑ p ∈ Nat.primesLE q, ∑ k ∈ Finset.Icc 1 (p.log q), 1 / ((k : ℝ) * (p : ℝ) ^ k)) -
          (∑ p ∈ Nat.primesLE q, -Real.log (1 - ((p : ℝ) ^ (N.factorization p + 1))⁻¹))) := by
    unfold caMiracleTerm
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h1 : (∑ p ∈ Nat.primesLE q,
        -((N.factorization p : ℝ) - (p.log q : ℝ)) * Real.log (p : ℝ) /
          ((q : ℝ) * Real.log (q : ℝ))) =
        -(∑ p ∈ Nat.primesLE q,
          ((N.factorization p : ℝ) - (p.log q : ℝ)) * Real.log (p : ℝ) /
            ((q : ℝ) * Real.log (q : ℝ))) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ ↦ by dsimp only [q]; ring
    rw [h1]
  rw [hca_log, hmir_sum]
  linarith [hmert_eq, hpsi_split]

private lemma neg_log_one_sub_inv_sub_sum_Icc_eq {p b : ℕ} (hp : p.Prime) :
    -Real.log (1 - (p : ℝ)⁻¹) - ∑ k ∈ Finset.Icc 1 b, 1 / ((k : ℝ) * (p : ℝ) ^ k) =
      ∑' m : ℕ, 1 / (((b + 1 + m : ℕ) : ℝ) * (p : ℝ) ^ (b + 1 + m)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hlt1 : |(p : ℝ)⁻¹| < 1 := by
    rw [abs_of_pos (by positivity), inv_lt_one_iff₀]; right; linarith
  have hsum := Real.hasSum_pow_div_log_of_abs_lt_one hlt1
  have hs_split := hsum.summable.sum_add_tsum_nat_add b
  have hlog_eq : ∑' n : ℕ, ((p : ℝ)⁻¹) ^ (n + 1) / ((n : ℝ) + 1) = -Real.log (1 - (p : ℝ)⁻¹) :=
    hsum.tsum_eq
  have hfin_eq : ∑ i ∈ Finset.range b, ((p : ℝ)⁻¹) ^ (i + 1) / ((i : ℝ) + 1) =
      ∑ k ∈ Finset.Icc 1 b, 1 / ((k : ℝ) * (p : ℝ) ^ k) := by
    have him : Finset.Icc 1 b = (Finset.range b).image (· + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨hk1, hkb⟩; exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; omega
    rw [him, Finset.sum_image (fun x _ y _ h ↦ by omega)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, inv_pow, one_div, div_eq_mul_inv, mul_inv_rev]
  have hinf_eq : (∑' m : ℕ, ((p : ℝ)⁻¹) ^ (m + b + 1) / (((m + b : ℕ) : ℝ) + 1)) =
      ∑' m : ℕ, 1 / (((b + 1 + m : ℕ) : ℝ) * (p : ℝ) ^ (b + 1 + m)) := by
    congr 1; ext m
    have hidx : m + b + 1 = b + 1 + m := by omega
    have h1 : (((p : ℝ)⁻¹) ^ (b + 1 + m)) = ((p : ℝ) ^ (b + 1 + m))⁻¹ := inv_pow _ _
    have h2 : (((m + b : ℕ) : ℝ) + 1) = ((b + 1 + m : ℕ) : ℝ) := by push_cast; ring
    rw [hidx, div_eq_mul_inv, h1, h2, one_div, mul_inv_rev]
  rw [← hlog_eq, ← hs_split, hfin_eq, hinf_eq]
  ring

private lemma tsum_tail_inv_div_le {p c : ℕ} (hp : p.Prime) (hc : 1 ≤ c) :
    (∑' m : ℕ, 1 / (((c + m : ℕ) : ℝ) * (p : ℝ) ^ (c + m))) ≤
      ((p : ℝ) / (((c : ℝ) * ((p : ℝ) - 1)) * (p : ℝ) ^ c)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hp_pos : 0 < (p : ℝ) := by linarith
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hterm_le : ∀ m : ℕ,
      1 / (((c + m : ℕ) : ℝ) * (p : ℝ) ^ (c + m)) ≤
        (1 / ((c : ℝ) * (p : ℝ) ^ c)) * ((p : ℝ)⁻¹) ^ m := by
    intro m
    have hcm : (c : ℝ) ≤ ((c + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right c m
    have hpow : (p : ℝ) ^ (c + m) = (p : ℝ) ^ c * (p : ℝ) ^ m := pow_add _ _ _
    calc 1 / (((c + m : ℕ) : ℝ) * (p : ℝ) ^ (c + m))
        = (((c + m : ℕ) : ℝ))⁻¹ * ((p : ℝ) ^ c)⁻¹ * ((p : ℝ)⁻¹) ^ m := by
          rw [hpow, one_div, mul_inv_rev, mul_inv_rev, inv_pow]; ring
      _ ≤ (c : ℝ)⁻¹ * ((p : ℝ) ^ c)⁻¹ * ((p : ℝ)⁻¹) ^ m := by
          gcongr
      _ = (1 / ((c : ℝ) * (p : ℝ) ^ c)) * ((p : ℝ)⁻¹) ^ m := by
          rw [one_div, mul_inv_rev]; ring
  have hs2 : Summable (fun m : ℕ ↦ (1 / ((c : ℝ) * (p : ℝ) ^ c)) * ((p : ℝ)⁻¹) ^ m) :=
    (summable_geometric_of_lt_one (by positivity)
      (by rw [inv_lt_one_iff₀]; right; linarith)).mul_left _
  have htsum := (hs2.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le).tsum_le_tsum hterm_le hs2
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity)
    (by rw [inv_lt_one_iff₀]; right; linarith)] at htsum
  have hgeom_eq : (1 - (p : ℝ)⁻¹)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
    field_simp [hp_pos.ne', (by linarith : (p : ℝ) - 1 ≠ 0)]
  rw [hgeom_eq] at htsum
  refine htsum.trans_eq ?_
  field_simp [hp_pos.ne', hc_pos.ne', (by linarith : (p : ℝ) - 1 ≠ 0)]

/-- Unconditionally, `caMiracleTerm N p ≤ 0` for every CA `N ≥ 2` and prime `p ≤ q`. -/
theorem caMiracleTerm_nonpos {N : ℕ} (hca : N.IsColossallyAbundant) (hN2 : 2 ≤ N)
    {p : ℕ} (hp : p ∈ Nat.primesLE N.greatestPrimeFactor) :
    caMiracleTerm N p ≤ 0 := by
  set q := N.greatestPrimeFactor
  set a := N.factorization p
  set b := Nat.log p q
  have hp_mem := Nat.mem_primesLE.mp hp
  have hp_pr : p.Prime := hp_mem.2
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
  have hp_pos : 0 < (p : ℝ) := by linarith
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  have hq2 : 2 ≤ q := hp_pr.two_le.trans hp_mem.1
  have hq_pos : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hlogq_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
  have hqm_pos : 0 < (q : ℝ) * Real.log (q : ℝ) := mul_pos hq_pos hlogq_pos
  have hab : b ≤ a := ca_factorization_ge_log hca hN2 hp
  have hseries := neg_log_one_sub_inv_sub_sum_Icc_eq (p := p) (b := b) hp_pr
  -- Split `∑' m, 1 / ((b + 1 + m) * p^(b + 1 + m))` into finite `k ∈ Icc (b+1) a` + tail `≥ a + 1`:
  have hlt1 : |(p : ℝ)⁻¹| < 1 := by
    rw [abs_of_pos (by positivity), inv_lt_one_iff₀]; right; linarith
  have hsum := Real.hasSum_pow_div_log_of_abs_lt_one hlt1
  have hsplit_a := hsum.summable.sum_add_tsum_nat_add a
  have hlog_eq : ∑' n : ℕ, ((p : ℝ)⁻¹) ^ (n + 1) / ((n : ℝ) + 1) = -Real.log (1 - (p : ℝ)⁻¹) :=
    hsum.tsum_eq
  have hsplit_sub : -Real.log (1 - (p : ℝ)⁻¹) -
      ∑ k ∈ Finset.Icc 1 b, 1 / ((k : ℝ) * (p : ℝ) ^ k) =
      (∑ k ∈ Finset.Icc (b + 1) a, 1 / ((k : ℝ) * (p : ℝ) ^ k)) +
        ∑' m : ℕ, 1 / (((a + 1 + m : ℕ) : ℝ) * (p : ℝ) ^ (a + 1 + m)) := by
    have ha_sum := neg_log_one_sub_inv_sub_sum_Icc_eq (p := p) (b := a) hp_pr
    have hsub : Finset.Icc 1 b ⊆ Finset.Icc 1 a := Finset.Icc_subset_Icc_right hab
    have hsdiff : Finset.Icc 1 a \ Finset.Icc 1 b = Finset.Icc (b + 1) a := by
      ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
    have hsplit_fin := Finset.sum_sdiff (f := fun k : ℕ ↦ 1 / ((k : ℝ) * (p : ℝ) ^ k)) hsub
    rw [hsdiff] at hsplit_fin
    linarith [ha_sum, hsplit_fin]
  have hmid_le : ∑ k ∈ Finset.Icc (b + 1) a, 1 / ((k : ℝ) * (p : ℝ) ^ k) ≤
      ((a : ℝ) - (b : ℝ)) * Real.log (p : ℝ) / ((q : ℝ) * Real.log (q : ℝ)) := by
    have hterm : ∀ k ∈ Finset.Icc (b + 1) a,
        1 / ((k : ℝ) * (p : ℝ) ^ k) ≤ Real.log (p : ℝ) / ((q : ℝ) * Real.log (q : ℝ)) := by
      intro k hk
      have hk1 : b + 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk_pos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hq_lt_pk : q < p ^ k := by
        have hb1 : q < p ^ (b + 1) := Nat.lt_pow_succ_log_self hp_pr.one_lt q
        exact hb1.trans_le (Nat.pow_le_pow_right hp_pr.pos hk1)
      have hq_lt_pk_r : (q : ℝ) < (p : ℝ) ^ k := by exact_mod_cast hq_lt_pk
      have hlog_cmp : Real.log (q : ℝ) < (k : ℝ) * Real.log (p : ℝ) := by
        have h := Real.log_lt_log hq_pos hq_lt_pk_r
        rwa [Real.log_pow] at h
      have hmul : (q : ℝ) * Real.log (q : ℝ) ≤ (k : ℝ) * (p : ℝ) ^ k * Real.log (p : ℝ) := by
        calc (q : ℝ) * Real.log (q : ℝ)
            ≤ (p : ℝ) ^ k * ((k : ℝ) * Real.log (p : ℝ)) :=
              mul_le_mul hq_lt_pk_r.le hlog_cmp.le hlogq_pos.le (by positivity)
          _ = (k : ℝ) * (p : ℝ) ^ k * Real.log (p : ℝ) := by ring
      rw [div_le_div_iff₀ (by positivity) hqm_pos]
      nlinarith [hlogp_pos]
    have hcard : ((Finset.Icc (b + 1) a).card : ℝ) = (a : ℝ) - (b : ℝ) := by
      rw [Nat.card_Icc]
      have : a + 1 - (b + 1) = a - b := by omega
      rw [this, Nat.cast_sub hab]
    calc ∑ k ∈ Finset.Icc (b + 1) a, 1 / ((k : ℝ) * (p : ℝ) ^ k)
        ≤ ∑ _ ∈ Finset.Icc (b + 1) a, Real.log (p : ℝ) / ((q : ℝ) * Real.log (q : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc (b + 1) a).card : ℝ) * (Real.log (p : ℝ) / ((q : ℝ) * Real.log (q : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((a : ℝ) - (b : ℝ)) * Real.log (p : ℝ) / ((q : ℝ) * Real.log (q : ℝ)) := by
          rw [hcard]; ring
  have hE_lb : ((p : ℝ) ^ (a + 1))⁻¹ ≤ -Real.log (1 - ((p : ℝ) ^ (a + 1))⁻¹) := by
    have hpos : 0 < 1 - ((p : ℝ) ^ (a + 1))⁻¹ := by
      have hp_a1 : (1 : ℝ) < (p : ℝ) ^ (a + 1) := one_lt_pow₀ (by linarith) (by omega)
      rw [sub_pos, inv_lt_one_iff₀]; right; exact hp_a1
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  have htail_le : (∑' m : ℕ, 1 / (((a + 1 + m : ℕ) : ℝ) * (p : ℝ) ^ (a + 1 + m))) ≤
      ((p : ℝ) ^ (a + 1))⁻¹ := by
    have hts := tsum_tail_inv_div_le (p := p) (c := a + 1) hp_pr (by omega)
    have hp_sub_pos : 0 < (p : ℝ) - 1 := by linarith
    have hcoeff : (p : ℝ) / (((a + 1 : ℕ) : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
      have ha1_ge1 : (2 : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by
        have : 1 ≤ a := by
          have := Nat.log_pos hp_pr.one_lt hp_mem.1
          omega
        exact_mod_cast (by omega : 2 ≤ a + 1)
      rw [div_le_one (mul_pos (by positivity) hp_sub_pos)]
      nlinarith
    have hpow_pos : (0 : ℝ) < (p : ℝ) ^ (a + 1) := by positivity
    calc (∑' m : ℕ, 1 / (((a + 1 + m : ℕ) : ℝ) * (p : ℝ) ^ (a + 1 + m)))
        ≤ (p : ℝ) / (((a + 1 : ℕ) : ℝ) * ((p : ℝ) - 1) * (p : ℝ) ^ (a + 1)) := hts
      _ = ((p : ℝ) / (((a + 1 : ℕ) : ℝ) * ((p : ℝ) - 1))) / (p : ℝ) ^ (a + 1) :=
          (div_div _ _ _).symm
      _ = ((p : ℝ) / (((a + 1 : ℕ) : ℝ) * ((p : ℝ) - 1))) * ((p : ℝ) ^ (a + 1))⁻¹ :=
          div_eq_mul_inv _ _
      _ ≤ 1 * ((p : ℝ) ^ (a + 1))⁻¹ :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = ((p : ℝ) ^ (a + 1))⁻¹ := one_mul _
  unfold caMiracleTerm
  change -((a : ℝ) - (b : ℝ)) * Real.log (p : ℝ) / ((q : ℝ) * Real.log (q : ℝ)) +
      ((-Real.log (1 - (p : ℝ)⁻¹) - ∑ k ∈ Finset.Icc 1 b, 1 / ((k : ℝ) * (p : ℝ) ^ k)) -
        (-Real.log (1 - ((p : ℝ) ^ (a + 1))⁻¹))) ≤ 0
  have hneg_alg : -((a : ℝ) - (b : ℝ)) * Real.log (p : ℝ) / ((q : ℝ) * Real.log (q : ℝ)) =
      -(((a : ℝ) - (b : ℝ)) * Real.log (p : ℝ) / ((q : ℝ) * Real.log (q : ℝ))) := by ring
  rw [hneg_alg]
  linarith [hsplit_sub, hmid_le, htail_le, hE_lb]

/-- Range-A signal bound: whenever `p ≤ q` has `p.log q = 1` and `N.factorization p = 1`,
`caMiracleTerm N p ≤ -(1/2 - 1/(3 * (p - 1))) / p²`. -/
theorem caMiracleTerm_le_of_eq_one {N p : ℕ} (hp_pr : p.Prime)
    (hb : p.log N.greatestPrimeFactor = 1) (ha : N.factorization p = 1) :
    caMiracleTerm N p ≤ -(1 / 2 - 1 / (3 * ((p : ℝ) - 1))) / (p : ℝ) ^ 2 := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
  have hp_pos : 0 < (p : ℝ) := by linarith
  have hp_sub : 0 < (p : ℝ) - 1 := by linarith
  have hlog_eq := neg_log_one_sub_inv_sub_sum_Icc_eq (p := p) (b := 1) hp_pr
  have hlt1 : |(p : ℝ)⁻¹| < 1 := by
    rw [abs_of_pos (by positivity), inv_lt_one_iff₀]; right; linarith
  have hts_sum : Summable (fun m : ℕ ↦ 1 / (((2 + m : ℕ) : ℝ) * (p : ℝ) ^ (2 + m))) := by
    have h1 := (summable_geometric_of_lt_one (by positivity)
      (by rw [inv_lt_one_iff₀]; right; linarith : (p : ℝ)⁻¹ < 1)).mul_left ((p : ℝ)⁻¹ ^ 2)
    refine h1.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    have hm_ge1 : (1 : ℝ) ≤ ((2 + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 + m)
    have hm_inv : (((2 + m : ℕ) : ℝ))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]; exact hm_ge1
    calc 1 / (((2 + m : ℕ) : ℝ) * (p : ℝ) ^ (2 + m))
        = (((2 + m : ℕ) : ℝ))⁻¹ * ((p : ℝ) ^ 2)⁻¹ * ((p : ℝ)⁻¹) ^ m := by
          rw [pow_add, one_div, mul_inv_rev, mul_inv_rev, inv_pow]; ring
      _ ≤ 1 * ((p : ℝ) ^ 2)⁻¹ * ((p : ℝ)⁻¹) ^ m := by
          gcongr
      _ = ((p : ℝ)⁻¹) ^ 2 * ((p : ℝ)⁻¹) ^ m := by rw [one_mul, ← inv_pow (p : ℝ) 2]
  have hpeel : (∑' m : ℕ, 1 / (((1 + 1 + m : ℕ) : ℝ) * (p : ℝ) ^ (1 + 1 + m))) =
      1 / (2 * (p : ℝ) ^ 2) + ∑' m : ℕ, 1 / (((3 + m : ℕ) : ℝ) * (p : ℝ) ^ (3 + m)) := by
    have h := hts_sum.tsum_eq_zero_add
    have heq1 : (∑' m : ℕ, 1 / (((1 + 1 + m : ℕ) : ℝ) * (p : ℝ) ^ (1 + 1 + m))) =
        ∑' m : ℕ, 1 / (((2 + m : ℕ) : ℝ) * (p : ℝ) ^ (2 + m)) := rfl
    have heq2 : (∑' m : ℕ, 1 / (((2 + (m + 1) : ℕ) : ℝ) * (p : ℝ) ^ (2 + (m + 1)))) =
        ∑' m : ℕ, 1 / (((3 + m : ℕ) : ℝ) * (p : ℝ) ^ (3 + m)) := by
      congr 1; ext m; rw [show 2 + (m + 1) = 3 + m by omega]
    rw [heq1, h, heq2]
    norm_num
  have htail3 : (∑' m : ℕ, 1 / (((3 + m : ℕ) : ℝ) * (p : ℝ) ^ (3 + m))) ≤
      1 / (3 * ((p : ℝ) - 1) * (p : ℝ) ^ 2) := by
    have hts := tsum_tail_inv_div_le (p := p) (c := 3) hp_pr (by norm_num)
    refine hts.trans_eq ?_
    have hp0 : (p : ℝ) ≠ 0 := hp_pos.ne'
    have hpm1 : (p : ℝ) - 1 ≠ 0 := hp_sub.ne'
    field_simp
    ring
  have hE_lb : 1 / (p : ℝ) ^ 2 ≤ -Real.log (1 - ((p : ℝ) ^ (1 + 1))⁻¹) := by
    have hp2_gt1 : (1 : ℝ) < (p : ℝ) ^ 2 := by nlinarith
    have hpos : 0 < 1 - ((p : ℝ) ^ (1 + 1))⁻¹ := by
      have hp_nat : 1 < p ^ (1 + 1) := one_lt_pow₀ hp_pr.one_lt (by omega)
      rw [sub_pos, inv_lt_one_iff₀]; right; exact_mod_cast hp_nat
    have h := Real.log_le_sub_one_of_pos hpos
    have : ((p : ℝ) ^ (1 + 1))⁻¹ = 1 / (p : ℝ) ^ 2 := by norm_num [one_div]
    linarith
  unfold caMiracleTerm
  rw [hb, ha]
  change -(((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) * Real.log (p : ℝ) /
      ((N.greatestPrimeFactor : ℝ) * Real.log (N.greatestPrimeFactor : ℝ)) +
      ((-Real.log (1 - (p : ℝ)⁻¹) - ∑ k ∈ Finset.Icc (1 : ℕ) 1, 1 / ((k : ℝ) * (p : ℝ) ^ k)) -
        (-Real.log (1 - ((p : ℝ) ^ (1 + 1))⁻¹))) ≤
    -(1 / 2 - 1 / (3 * ((p : ℝ) - 1))) / (p : ℝ) ^ 2
  have hneg0 : -(((1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) * Real.log (p : ℝ) /
      ((N.greatestPrimeFactor : ℝ) * Real.log (N.greatestPrimeFactor : ℝ)) = 0 := by ring
  rw [hneg0, zero_add]
  have hsub_le : (-Real.log (1 - (p : ℝ)⁻¹) -
        ∑ k ∈ Finset.Icc (1 : ℕ) 1, 1 / ((k : ℝ) * (p : ℝ) ^ k)) ≤
      1 / (2 * (p : ℝ) ^ 2) + 1 / (3 * ((p : ℝ) - 1) * (p : ℝ) ^ 2) := by
    rw [hlog_eq, hpeel]
    gcongr
  have halg : 1 / (2 * (p : ℝ) ^ 2) + 1 / (3 * ((p : ℝ) - 1) * (p : ℝ) ^ 2) - 1 / (p : ℝ) ^ 2 =
      -(1 / 2 - 1 / (3 * ((p : ℝ) - 1))) / (p : ℝ) ^ 2 := by
    have hp0 : (p : ℝ) ≠ 0 := hp_pos.ne'
    have hpm1 : (p : ℝ) - 1 ≠ 0 := hp_sub.ne'
    field_simp
    ring
  linarith [hsub_le, hE_lb, halg]

/-! ### 4. Upper Bounds on `L - ψ(q)` and General Robin Margin Reduction -/

/-- For a CA number `N ≥ 720720` with `q = N.greatestPrimeFactor`, `q' = nextPrime q`, and any
upper bounds `(q' : ℝ) ≤ Bp`, `√(2*(Bp+1)) ≤ Y2HI`, `(3*(Bp+1))^(1/3) ≤ Y3HI`,
`Real.log N - ψ(q) ≤ (139 / 100) * Y2HI + Y3HI * (2 + Real.log (Real.log Bp))` (provided `q' ≤ 2 * q`). -/
theorem ca_log_sub_psi_le_coarse {N : ℕ} (hca : N.IsColossallyAbundant) (hN : 720720 ≤ N)
    {Bp Y2HI Y3HI : ℝ} (hBp : (Nat.nextPrime N.greatestPrimeFactor : ℝ) ≤ Bp)
    (hY2 : Real.sqrt (2 * (Bp + 1)) ≤ Y2HI)
    (hY3 : (3 * (Bp + 1)) ^ ((1 : ℝ) / 3) ≤ Y3HI)
    (hq'_2q : (Nat.nextPrime N.greatestPrimeFactor : ℝ) + 1 ≤ 2 * (N.greatestPrimeFactor : ℝ)) :
    Real.log (N : ℝ) - Chebyshev.psi (N.greatestPrimeFactor : ℝ) ≤
      (139 / 100 : ℝ) * Y2HI + Y3HI * (2 + Real.log (Real.log Bp)) := by
  have hN2 : 2 ≤ N := by omega
  set q := N.greatestPrimeFactor
  set q' := Nat.nextPrime q
  have hq13 : 13 ≤ q := thirteen_le_greatestPrimeFactor_of_ca_ge_720720 hca hN
  have hq'_pr : q'.Prime := Nat.nextPrime_prime q
  have hq'_gt : q < q' := Nat.lt_nextPrime q
  have hq_pos : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq'_pos : 0 < (q' : ℝ) := by exact_mod_cast hq'_pr.pos
  have hBp_pos : 0 < Bp := hq'_pos.trans_le hBp
  have hlogq'_pos : 0 < Real.log (q' : ℝ) := Real.log_pos (by linarith [show (14 : ℝ) ≤ (q' : ℝ) by exact_mod_cast (by omega : 14 ≤ q')])
  have hlogBp_gt2 : 2 < Real.log Bp := by
    have he2 : Real.exp 2 < (14 : ℝ) := by
      have he := Real.exp_one_lt_d9
      have hep := Real.exp_pos 1
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have h14_Bp : (14 : ℝ) ≤ Bp := by
      have : (14 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast (by omega : 14 ≤ q')
      linarith
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) (he2.trans_le h14_Bp)
  have hL_sub_psi : Real.log (N : ℝ) - Chebyshev.psi (q : ℝ) =
      ∑ p ∈ Nat.primesLE q, ((N.factorization p : ℝ) - (p.log q : ℝ)) * Real.log (p : ℝ) := by
    have hlogN : Real.log (N : ℝ) =
        ∑ p ∈ Nat.primesLE q, (N.factorization p : ℝ) * Real.log (p : ℝ) := by
      have hN0 : N ≠ 0 := by omega
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN0]
      dsimp only [Finsupp.prod]
      rw [Nat.support_factorization, Nat.cast_prod, Real.log_prod]
      · simp_rw [Nat.cast_pow, Real.log_pow]
        rw [PaperLib.ArithmeticFunction.primeFactors_eq_primesLE_of_isColossallyAbundant hca hN2]
      · intro p hp
        simp only [Nat.cast_pow]
        exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
    rw [hlogN, Chebyshev.psi_eq_sum_mul_log_prime q, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  obtain ⟨ε, _, hεN⟩ := id hca
  have hε_lb : 1 / (((q' : ℝ) + 1) * Real.log (q' : ℝ)) ≤ ε :=
    (inv_succ_mul_log_le_caCriticalParam_one hq'_pr).trans (caCriticalParam_ge_nextPrime_one hεN hN2)
  have hterm_le : ∀ p ∈ Nat.primesLE q,
      ((N.factorization p : ℝ) - (p.log q : ℝ)) * Real.log (p : ℝ) ≤
        (if (p : ℝ) ≤ Y2HI then Real.log (p : ℝ) else 0) +
          (if (p : ℝ) ≤ Y3HI then (2 + Real.log (Real.log Bp)) else 0) := by
    intro p hp
    have hp_pr := (Nat.mem_primesLE.mp hp).2
    have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp_pr.pos
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_pr.one_lt)
    have hpb1 : 1 ≤ p.log q := Nat.log_pos hp_pr.one_lt (Nat.mem_primesLE.mp hp).1
    have hab : p.log q ≤ N.factorization p := ca_factorization_ge_log hca hN2 hp
    by_cases hpY2 : (p : ℝ) ≤ Y2HI
    · simp only [hpY2, ite_true]
      by_cases hpY3 : (p : ℝ) ≤ Y3HI
      · simp only [hpY3, ite_true]
        have ha1 : 1 ≤ N.factorization p := hpb1.trans hab
        have hε_ub : ε ≤ 1 / ((p : ℝ) ^ N.factorization p * Real.log (p : ℝ)) :=
          (((Nat.isColossallyAbundantAt_iff_factorization hεN.pos).mp hεN p hp_pr).1 ha1).trans
            (caCriticalParam_le_inv_pow_mul_log hp_pr ha1)
        have hpa : (p : ℝ) ^ N.factorization p ≤
            ((q' : ℝ) + 1) * Real.log (q' : ℝ) / Real.log (p : ℝ) := by
          have h1 : (p : ℝ) ^ N.factorization p * Real.log (p : ℝ) ≤ ((q' : ℝ) + 1) * Real.log (q' : ℝ) := by
            have := hε_lb.trans hε_ub
            rwa [one_div_le_one_div (by positivity) (by positivity)] at this
          exact (le_div_iff₀ hlogp_pos).mpr h1
        have hpb : (q : ℝ) / (p : ℝ) < (p : ℝ) ^ p.log q := by
          have h1 : q < p ^ (p.log q + 1) := Nat.lt_pow_succ_log_self hp_pr.one_lt q
          have h2 : (q : ℝ) < (p : ℝ) ^ p.log q * (p : ℝ) := by
            exact_mod_cast (by rwa [pow_succ] at h1)
          exact (div_lt_iff₀ hp_pos).mpr h2
        have hratio : (p : ℝ) ^ (N.factorization p - p.log q) ≤
            (((q' : ℝ) + 1) / (q : ℝ)) * (p : ℝ) * (Real.log (q' : ℝ) / Real.log (p : ℝ)) := by
          have hsub : (p : ℝ) ^ N.factorization p =
              (p : ℝ) ^ (N.factorization p - p.log q) * (p : ℝ) ^ p.log q := by
            rw [← pow_add, Nat.sub_add_cancel hab]
          have hp_b_pos : 0 < (p : ℝ) ^ p.log q := by positivity
          calc (p : ℝ) ^ (N.factorization p - p.log q)
              = (p : ℝ) ^ N.factorization p / (p : ℝ) ^ p.log q := by
                rw [hsub, mul_div_cancel_right₀ _ hp_b_pos.ne']
            _ ≤ (((q' : ℝ) + 1) * Real.log (q' : ℝ) / Real.log (p : ℝ)) / ((q : ℝ) / (p : ℝ)) :=
                div_le_div₀ (by positivity) hpa (by positivity) hpb.le
            _ = (((q' : ℝ) + 1) / (q : ℝ)) * (p : ℝ) * (Real.log (q' : ℝ) / Real.log (p : ℝ)) := by
                field_simp [hq_pos.ne', hp_pos.ne', hlogp_pos.ne']
        have hlog_sub := Real.log_le_log (by positivity) hratio
        rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) hp_pos.ne', Nat.cast_sub hab] at hlog_sub
        have hl1 : Real.log (((q' : ℝ) + 1) / (q : ℝ)) ≤ 1 := by
          have h1 : ((q' : ℝ) + 1) / (q : ℝ) ≤ 2 := (div_le_iff₀ hq_pos).mpr (by linarith)
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          exact (Real.log_le_log (by positivity) (h1.trans h2)).trans_eq (Real.log_exp 1)
        have hl2 : Real.log (Real.log (q' : ℝ) / Real.log (p : ℝ)) ≤ 1 + Real.log (Real.log Bp) := by
          have hlogp_ge : (1 / 2 : ℝ) ≤ Real.log (p : ℝ) := by
            have hp2_log : Real.log (2 : ℝ) ≤ Real.log (p : ℝ) :=
              Real.log_le_log (by norm_num) (by exact_mod_cast hp_pr.two_le)
            linarith [Real.log_two_gt_d9]
          have hdiv_le : Real.log (q' : ℝ) / Real.log (p : ℝ) ≤ Real.exp 1 * Real.log Bp := by
            have h1 : Real.log (q' : ℝ) ≤ Real.log Bp := Real.log_le_log hq'_pos hBp
            have h2 : Real.log (q' : ℝ) / Real.log (p : ℝ) ≤ 2 * Real.log Bp := by
              rw [div_le_iff₀ hlogp_pos]
              have hBp_nn : 0 ≤ Real.log Bp := by linarith [hlogBp_gt2]
              nlinarith
            have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
            have h14_Bp : (14 : ℝ) ≤ Bp :=
              (show (14 : ℝ) ≤ (q' : ℝ) from by exact_mod_cast (by omega : 14 ≤ q')).trans hBp
            have hlogBp_pos : 0 < Real.log Bp := by linarith [hlogBp_gt2]
            nlinarith [hlogBp_pos]
          have hlog_prod := Real.log_le_log (by positivity) hdiv_le
          rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith [hlogBp_gt2]), Real.log_exp] at hlog_prod
          exact hlog_prod
        linarith
      · simp only [hpY3, ite_false, add_zero]
        have hgt3 : (3 * ((q' : ℝ) + 1)) ^ ((1 : ℝ) / 3) < (p : ℝ) := by
          have h1 : (3 * ((q' : ℝ) + 1)) ^ ((1 : ℝ) / 3) ≤ (3 * (Bp + 1)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          linarith
        have ha_le2 := ca_factorization_le_two_of_gt_cbrt_three hca hN2 hp hgt3
        have hdiff_le : (N.factorization p : ℝ) - (p.log q : ℝ) ≤ 1 := by
          have : N.factorization p ≤ 2 := ha_le2
          have : 1 ≤ p.log q := hpb1
          have h_nat : N.factorization p - p.log q ≤ 1 := by omega
          have hsub_cast : (N.factorization p : ℝ) - (p.log q : ℝ) = ((N.factorization p - p.log q : ℕ) : ℝ) :=
            (Nat.cast_sub hab).symm
          rw [hsub_cast]
          exact_mod_cast h_nat
        exact mul_le_of_le_one_left hlogp_pos.le hdiff_le
    · simp only [hpY2, ite_false]
      have hgt2 : Real.sqrt (2 * ((q' : ℝ) + 1)) < (p : ℝ) := by
        have h1 : Real.sqrt (2 * ((q' : ℝ) + 1)) ≤ Real.sqrt (2 * (Bp + 1)) :=
          Real.sqrt_le_sqrt (by linarith)
        linarith
      have ha1 := ca_factorization_eq_one_of_gt_sqrt_two hca hN2 hp hgt2
      have hb_eq1 : p.log q = 1 := by omega
      rw [ha1, hb_eq1, sub_self, zero_mul]
      by_cases hpY3 : (p : ℝ) ≤ Y3HI
      · simp only [hpY3, ite_true, zero_add]
        linarith [Real.log_pos (by linarith [hlogBp_gt2] : 1 < Real.log Bp)]
      · simp only [hpY3, ite_false, add_zero]
        exact le_rfl
  have hY2_nn : 0 ≤ Y2HI := (Real.sqrt_nonneg _).trans hY2
  have hY3_nn : 0 ≤ Y3HI := (Real.rpow_nonneg (by positivity) _).trans hY3
  have hθY2 : ∑ p ∈ Nat.primesLE q, (if (p : ℝ) ≤ Y2HI then Real.log (p : ℝ) else 0) ≤
      Chebyshev.theta Y2HI := by
    rw [Chebyshev.theta_eq_sum_primesLE]
    have hsub : (Nat.primesLE q).filter (fun p : ℕ ↦ (p : ℝ) ≤ Y2HI) ⊆ Nat.primesLE ⌊Y2HI⌋₊ := by
      intro p hp
      simp only [Finset.mem_filter, Nat.mem_primesLE] at hp ⊢
      exact ⟨Nat.le_floor hp.2, hp.1.2⟩
    rw [← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ Real.log_natCast_nonneg p
  have hcardY3 : ∑ p ∈ Nat.primesLE q, (if (p : ℝ) ≤ Y3HI then (2 + Real.log (Real.log Bp)) else 0) ≤
      Y3HI * (2 + Real.log (Real.log Bp)) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hsub : (Nat.primesLE q).filter (fun p : ℕ ↦ (p : ℝ) ≤ Y3HI) ⊆ Finset.Icc 1 ⌊Y3HI⌋₊ := by
      intro p hp
      simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Icc] at hp ⊢
      exact ⟨hp.1.2.pos, Nat.le_floor hp.2⟩
    have hcard : (((Nat.primesLE q).filter (fun p : ℕ ↦ (p : ℝ) ≤ Y3HI)).card : ℝ) ≤ Y3HI := by
      have h1 : ((Nat.primesLE q).filter (fun p : ℕ ↦ (p : ℝ) ≤ Y3HI)).card ≤ ⌊Y3HI⌋₊ := by
        calc ((Nat.primesLE q).filter (fun p : ℕ ↦ (p : ℝ) ≤ Y3HI)).card
            ≤ (Finset.Icc 1 ⌊Y3HI⌋₊).card := Finset.card_le_card hsub
          _ = ⌊Y3HI⌋₊ := by rw [Nat.card_Icc]; omega
      exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hY3_nn)
    have hll : 0 ≤ 2 + Real.log (Real.log Bp) := by
      have := Real.log_pos (by linarith : 1 < Real.log Bp)
      linarith
    exact mul_le_mul_of_nonneg_right hcard hll
  have hθ_ub : Chebyshev.theta Y2HI ≤ (139 / 100 : ℝ) * Y2HI := by
    have h := Chebyshev.theta_le_log4_mul_x hY2_nn
    have h4 : Real.log 4 ≤ (139 / 100 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      linarith [Real.log_two_lt_d9]
    nlinarith
  rw [hL_sub_psi]
  calc ∑ p ∈ Nat.primesLE q, ((N.factorization p : ℝ) - (p.log q : ℝ)) * Real.log (p : ℝ)
      ≤ ∑ p ∈ Nat.primesLE q, ((if (p : ℝ) ≤ Y2HI then Real.log (p : ℝ) else 0) +
          (if (p : ℝ) ≤ Y3HI then (2 + Real.log (Real.log Bp)) else 0)) :=
        Finset.sum_le_sum hterm_le
    _ = (∑ p ∈ Nat.primesLE q, if (p : ℝ) ≤ Y2HI then Real.log (p : ℝ) else 0) +
          (∑ p ∈ Nat.primesLE q, if (p : ℝ) ≤ Y3HI then (2 + Real.log (Real.log Bp)) else 0) :=
        Finset.sum_add_distrib
    _ ≤ (139 / 100 : ℝ) * Y2HI + Y3HI * (2 + Real.log (Real.log Bp)) := by linarith

/-- Sharp Regime-2 version: when `100000 ≤ q` and `√q ≤ Y2HI` with `Y3HI ≤ √A` (for `A ≤ q`),
primes in `(Y3HI, √A]` contribute `0` because `b_p ≥ 2` and `a_p ≤ 2`, giving
`Real.log N - ψ(q) ≤ (θ Y2HI - θ (√A)) + Y3HI * (4 + Real.log (Real.log Bp))`. -/
theorem ca_log_sub_psi_le_sharp {N : ℕ} (hca : N.IsColossallyAbundant) (hN : 720720 ≤ N)
    {A Bp Y2HI Y3HI : ℝ} (hA : 100000 ≤ A) (hAq : A ≤ (N.greatestPrimeFactor : ℝ))
    (hBp : (Nat.nextPrime N.greatestPrimeFactor : ℝ) ≤ Bp)
    (hY2 : Real.sqrt (2 * (Bp + 1)) ≤ Y2HI)
    (hY3 : (3 * (Bp + 1)) ^ ((1 : ℝ) / 3) ≤ Y3HI)
    (hY3_sqA : Y3HI ≤ Real.sqrt A)
    (hq'_2q : (Nat.nextPrime N.greatestPrimeFactor : ℝ) + 1 ≤ 2 * (N.greatestPrimeFactor : ℝ)) :
    Real.log (N : ℝ) - Chebyshev.psi (N.greatestPrimeFactor : ℝ) ≤
      (Chebyshev.theta Y2HI - Chebyshev.theta (Real.sqrt A)) +
        Y3HI * (4 + Real.log (Real.log Bp)) := by
  have hN2 : 2 ≤ N := by omega
  set q := N.greatestPrimeFactor
  set q' := Nat.nextPrime q
  have hq13 : 13 ≤ q := thirteen_le_greatestPrimeFactor_of_ca_ge_720720 hca hN
  have hq'_pr : q'.Prime := Nat.nextPrime_prime q
  have hq'_gt : q < q' := Nat.lt_nextPrime q
  have hq_pos : 0 < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq'_pos : 0 < (q' : ℝ) := by exact_mod_cast hq'_pr.pos
  have hBp_pos : 0 < Bp := hq'_pos.trans_le hBp
  have hlogq'_pos : 0 < Real.log (q' : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < q'))
  have hlogBp_gt2 : 2 < Real.log Bp := by
    have he2 : Real.exp 2 < (14 : ℝ) := by
      have he := Real.exp_one_lt_d9
      have hep := Real.exp_pos 1
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have h14_Bp : (14 : ℝ) ≤ Bp := by
      have : (14 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast (by omega : 14 ≤ q')
      linarith
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) (he2.trans_le h14_Bp)
  have hL_sub_psi : Real.log (N : ℝ) - Chebyshev.psi (q : ℝ) =
      ∑ p ∈ Nat.primesLE q, ((N.factorization p : ℝ) - (p.log q : ℝ)) * Real.log (p : ℝ) := by
    have hlogN : Real.log (N : ℝ) =
        ∑ p ∈ Nat.primesLE q, (N.factorization p : ℝ) * Real.log (p : ℝ) := by
      have hN0 : N ≠ 0 := by omega
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN0]
      dsimp only [Finsupp.prod]
      rw [Nat.support_factorization, Nat.cast_prod, Real.log_prod]
      · simp_rw [Nat.cast_pow, Real.log_pow]
        rw [PaperLib.ArithmeticFunction.primeFactors_eq_primesLE_of_isColossallyAbundant hca hN2]
      · intro p hp
        simp only [Nat.cast_pow]
        exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
    rw [hlogN, Chebyshev.psi_eq_sum_mul_log_prime q, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  obtain ⟨ε, _, hεN⟩ := id hca
  have hε_lb : 1 / (((q' : ℝ) + 1) * Real.log (q' : ℝ)) ≤ ε :=
    (inv_succ_mul_log_le_caCriticalParam_one hq'_pr).trans (caCriticalParam_ge_nextPrime_one hεN hN2)
  have hterm_le : ∀ p ∈ Nat.primesLE q,
      ((N.factorization p : ℝ) - (p.log q : ℝ)) * Real.log (p : ℝ) ≤
        (if Real.sqrt A < (p : ℝ) ∧ (p : ℝ) ≤ Y2HI then Real.log (p : ℝ) else 0) +
          (if (p : ℝ) ≤ Y3HI then Real.log (p : ℝ) + (2 + Real.log (Real.log Bp)) else 0) := by
    intro p hp
    have hp_pr := (Nat.mem_primesLE.mp hp).2
    have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp_pr.pos
    have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp_pr.one_lt)
    have hpb1 : 1 ≤ p.log q := Nat.log_pos hp_pr.one_lt (Nat.mem_primesLE.mp hp).1
    have hab : p.log q ≤ N.factorization p := ca_factorization_ge_log hca hN2 hp
    by_cases hpY3 : (p : ℝ) ≤ Y3HI
    · simp only [hpY3, ite_true]
      have hsqA_nn : 0 ≤ (if Real.sqrt A < (p : ℝ) ∧ (p : ℝ) ≤ Y2HI then Real.log (p : ℝ) else 0) := by
        split_ifs <;> linarith
      have ha1 : 1 ≤ N.factorization p := hpb1.trans hab
      have hε_ub : ε ≤ 1 / ((p : ℝ) ^ N.factorization p * Real.log (p : ℝ)) :=
        (((Nat.isColossallyAbundantAt_iff_factorization hεN.pos).mp hεN p hp_pr).1 ha1).trans
          (caCriticalParam_le_inv_pow_mul_log hp_pr ha1)
      have hpa : (p : ℝ) ^ N.factorization p ≤
          ((q' : ℝ) + 1) * Real.log (q' : ℝ) / Real.log (p : ℝ) := by
        have h1 : (p : ℝ) ^ N.factorization p * Real.log (p : ℝ) ≤ ((q' : ℝ) + 1) * Real.log (q' : ℝ) := by
          have := hε_lb.trans hε_ub
          rwa [one_div_le_one_div (by positivity) (by positivity)] at this
        exact (le_div_iff₀ hlogp_pos).mpr h1
      have hpb : (q : ℝ) / (p : ℝ) < (p : ℝ) ^ p.log q := by
        have h1 : q < p ^ (p.log q + 1) := Nat.lt_pow_succ_log_self hp_pr.one_lt q
        have h2 : (q : ℝ) < (p : ℝ) ^ p.log q * (p : ℝ) := by exact_mod_cast (by rwa [pow_succ] at h1)
        exact (div_lt_iff₀ hp_pos).mpr h2
      have hratio : (p : ℝ) ^ (N.factorization p - p.log q) ≤
          (((q' : ℝ) + 1) / (q : ℝ)) * (p : ℝ) * (Real.log (q' : ℝ) / Real.log (p : ℝ)) := by
        have hsub : (p : ℝ) ^ N.factorization p =
            (p : ℝ) ^ (N.factorization p - p.log q) * (p : ℝ) ^ p.log q := by
          rw [← pow_add, Nat.sub_add_cancel hab]
        have hp_b_pos : 0 < (p : ℝ) ^ p.log q := by positivity
        calc (p : ℝ) ^ (N.factorization p - p.log q)
            = (p : ℝ) ^ N.factorization p / (p : ℝ) ^ p.log q := by
              rw [hsub, mul_div_cancel_right₀ _ hp_b_pos.ne']
          _ ≤ (((q' : ℝ) + 1) * Real.log (q' : ℝ) / Real.log (p : ℝ)) / ((q : ℝ) / (p : ℝ)) :=
              div_le_div₀ (by positivity) hpa (by positivity) hpb.le
          _ = (((q' : ℝ) + 1) / (q : ℝ)) * (p : ℝ) * (Real.log (q' : ℝ) / Real.log (p : ℝ)) := by
              field_simp [hq_pos.ne', hp_pos.ne', hlogp_pos.ne']
      have hlog_sub := Real.log_le_log (by positivity) hratio
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) hp_pos.ne', Nat.cast_sub hab] at hlog_sub
      have hl1 : Real.log (((q' : ℝ) + 1) / (q : ℝ)) ≤ 1 := by
        have h1 : ((q' : ℝ) + 1) / (q : ℝ) ≤ 2 := (div_le_iff₀ hq_pos).mpr (by linarith)
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        exact (Real.log_le_log (by positivity) (h1.trans h2)).trans_eq (Real.log_exp 1)
      have hl2 : Real.log (Real.log (q' : ℝ) / Real.log (p : ℝ)) ≤ 1 + Real.log (Real.log Bp) := by
        have hlogp_ge : (1 / 2 : ℝ) ≤ Real.log (p : ℝ) := by
          have hp2_log : Real.log (2 : ℝ) ≤ Real.log (p : ℝ) :=
            Real.log_le_log (by norm_num) (by exact_mod_cast hp_pr.two_le)
          linarith [Real.log_two_gt_d9]
        have hdiv_le : Real.log (q' : ℝ) / Real.log (p : ℝ) ≤ Real.exp 1 * Real.log Bp := by
          have h1 : Real.log (q' : ℝ) ≤ Real.log Bp := Real.log_le_log hq'_pos hBp
          have h2 : Real.log (q' : ℝ) / Real.log (p : ℝ) ≤ 2 * Real.log Bp := by
            rw [div_le_iff₀ hlogp_pos]
            have hBp_nn : 0 ≤ Real.log Bp := by linarith [hlogBp_gt2]
            nlinarith
          have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h14_Bp : (14 : ℝ) ≤ Bp :=
            (show (14 : ℝ) ≤ (q' : ℝ) from by exact_mod_cast (by omega : 14 ≤ q')).trans hBp
          have hlogBp_pos : 0 < Real.log Bp := by linarith [hlogBp_gt2]
          nlinarith [hlogBp_pos]
        have hlog_prod := Real.log_le_log (by positivity) hdiv_le
        rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith [hlogBp_gt2]), Real.log_exp] at hlog_prod
        exact hlog_prod
      linarith
    · simp only [hpY3, ite_false, add_zero]
      have hgt3 : (3 * ((q' : ℝ) + 1)) ^ ((1 : ℝ) / 3) < (p : ℝ) := by
        have h1 : (3 * ((q' : ℝ) + 1)) ^ ((1 : ℝ) / 3) ≤ (3 * (Bp + 1)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        linarith
      have ha_le2 := ca_factorization_le_two_of_gt_cbrt_three hca hN2 hp hgt3
      by_cases hp_sqA : (p : ℝ) ≤ Real.sqrt A
      · have hnot : ¬ (Real.sqrt A < (p : ℝ) ∧ (p : ℝ) ≤ Y2HI) := fun h ↦ by linarith [h.1]
        simp only [hnot, ite_false]
        have hp2_le_q : p ^ 2 ≤ q := by
          have h1 : (p : ℝ) ^ 2 ≤ A := by
            have := Real.sq_sqrt (by linarith : 0 ≤ A)
            nlinarith [Real.sqrt_nonneg A]
          exact_mod_cast h1.trans hAq
        have hb2 : 2 ≤ p.log q := Nat.le_log_of_pow_le hp_pr.one_lt hp2_le_q
        have ha_eq2 : N.factorization p = 2 := by omega
        have hb_eq2 : p.log q = 2 := by omega
        rw [ha_eq2, hb_eq2, sub_self, zero_mul]
      · have hsqA_lt : Real.sqrt A < (p : ℝ) := lt_of_not_ge hp_sqA
        by_cases hpY2 : (p : ℝ) ≤ Y2HI
        · simp only [hsqA_lt, hpY2, and_self, ite_true]
          have hdiff_le : (N.factorization p : ℝ) - (p.log q : ℝ) ≤ 1 := by
            have : N.factorization p ≤ 2 := ha_le2
            have : 1 ≤ p.log q := hpb1
            have h_nat : N.factorization p - p.log q ≤ 1 := by omega
            have hsub_cast : (N.factorization p : ℝ) - (p.log q : ℝ) = ((N.factorization p - p.log q : ℕ) : ℝ) :=
              (Nat.cast_sub hab).symm
            rw [hsub_cast]
            exact_mod_cast h_nat
          exact mul_le_of_le_one_left hlogp_pos.le hdiff_le
        · have hnot : ¬ (Real.sqrt A < (p : ℝ) ∧ (p : ℝ) ≤ Y2HI) := fun h ↦ hpY2 h.2
          simp only [hnot, ite_false]
          have hgt2 : Real.sqrt (2 * ((q' : ℝ) + 1)) < (p : ℝ) := by
            have h1 : Real.sqrt (2 * ((q' : ℝ) + 1)) ≤ Real.sqrt (2 * (Bp + 1)) :=
              Real.sqrt_le_sqrt (by linarith)
            linarith
          have ha1 := ca_factorization_eq_one_of_gt_sqrt_two hca hN2 hp hgt2
          have hb_eq1 : p.log q = 1 := by omega
          rw [ha1, hb_eq1, sub_self, zero_mul]
  have hY2_nn : 0 ≤ Y2HI := (Real.sqrt_nonneg _).trans hY2
  have hY3_nn : 0 ≤ Y3HI := (Real.rpow_nonneg (by positivity) _).trans hY3
  have hsqA_le_Y2 : Real.sqrt A ≤ Y2HI := by
    have hAq' : A ≤ (q' : ℝ) := hAq.trans (by exact_mod_cast hq'_gt.le)
    have h1 : Real.sqrt A ≤ Real.sqrt (2 * (Bp + 1)) := Real.sqrt_le_sqrt (by linarith)
    exact h1.trans hY2
  have hθ_diff : ∑ p ∈ Nat.primesLE q,
      (if Real.sqrt A < (p : ℝ) ∧ (p : ℝ) ≤ Y2HI then Real.log (p : ℝ) else 0) ≤
      Chebyshev.theta Y2HI - Chebyshev.theta (Real.sqrt A) := by
    rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
    have hsub : Nat.primesLE ⌊Real.sqrt A⌋₊ ⊆ Nat.primesLE ⌊Y2HI⌋₊ := fun p hp ↦ by
      rw [Nat.mem_primesLE] at hp ⊢
      exact ⟨hp.1.trans (Nat.floor_mono hsqA_le_Y2), hp.2⟩
    rw [← Finset.sum_sdiff_eq_sub hsub, ← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun p _ _ ↦ Real.log_natCast_nonneg p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesLE] at hp ⊢
    refine ⟨⟨Nat.le_floor hp.2.2, hp.1.2⟩, fun h ↦ ?_⟩
    have hp_le : (p : ℝ) ≤ Real.sqrt A := (Nat.cast_le.mpr h.1).trans (Nat.floor_le (Real.sqrt_nonneg A))
    linarith [hp.2.1]
  have hθY3 : ∑ p ∈ Nat.primesLE q,
      (if (p : ℝ) ≤ Y3HI then Real.log (p : ℝ) + (2 + Real.log (Real.log Bp)) else 0) ≤
      Y3HI * (4 + Real.log (Real.log Bp)) := by
    rw [← Finset.sum_filter, Finset.sum_add_distrib]
    have h1 : ∑ p ∈ (Nat.primesLE q).filter (fun p : ℕ ↦ (p : ℝ) ≤ Y3HI), Real.log (p : ℝ) ≤
        Chebyshev.theta Y3HI := by
      rw [Chebyshev.theta_eq_sum_primesLE]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) fun p _ _ ↦ Real.log_natCast_nonneg p
      simp only [Finset.mem_filter, Nat.mem_primesLE] at hp ⊢
      exact ⟨Nat.le_floor hp.2, hp.1.2⟩
    have hθ_ub : Chebyshev.theta Y3HI ≤ 2 * Y3HI := by
      have h4 := Chebyshev.theta_le_log4_mul_x hY3_nn
      have hlog4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
        norm_num
        linarith [Real.log_two_lt_d9]
      nlinarith
    have h2 : ∑ _ ∈ (Nat.primesLE q).filter (fun p : ℕ ↦ (p : ℝ) ≤ Y3HI), (2 + Real.log (Real.log Bp)) ≤
        Y3HI * (2 + Real.log (Real.log Bp)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hsub : (Nat.primesLE q).filter (fun p : ℕ ↦ (p : ℝ) ≤ Y3HI) ⊆ Finset.Icc 1 ⌊Y3HI⌋₊ := by
        intro p hp
        simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Icc] at hp ⊢
        exact ⟨hp.1.2.pos, Nat.le_floor hp.2⟩
      have hcard : (((Nat.primesLE q).filter (fun p : ℕ ↦ (p : ℝ) ≤ Y3HI)).card : ℝ) ≤ Y3HI := by
        have hk : ((Nat.primesLE q).filter (fun p : ℕ ↦ (p : ℝ) ≤ Y3HI)).card ≤ ⌊Y3HI⌋₊ := by
          calc ((Nat.primesLE q).filter (fun p : ℕ ↦ (p : ℝ) ≤ Y3HI)).card
              ≤ (Finset.Icc 1 ⌊Y3HI⌋₊).card := Finset.card_le_card hsub
            _ = ⌊Y3HI⌋₊ := by rw [Nat.card_Icc]; omega
        exact (Nat.cast_le.mpr hk).trans (Nat.floor_le hY3_nn)
      have hll : 0 ≤ 2 + Real.log (Real.log Bp) := by
        have := Real.log_pos (by linarith : 1 < Real.log Bp)
        linarith
      exact mul_le_mul_of_nonneg_right hcard hll
    linarith
  rw [hL_sub_psi]
  calc ∑ p ∈ Nat.primesLE q, ((N.factorization p : ℝ) - (p.log q : ℝ)) * Real.log (p : ℝ)
      ≤ ∑ p ∈ Nat.primesLE q, ((if Real.sqrt A < (p : ℝ) ∧ (p : ℝ) ≤ Y2HI then Real.log (p : ℝ) else 0) +
          (if (p : ℝ) ≤ Y3HI then Real.log (p : ℝ) + (2 + Real.log (Real.log Bp)) else 0)) :=
        Finset.sum_le_sum hterm_le
    _ = (∑ p ∈ Nat.primesLE q, if Real.sqrt A < (p : ℝ) ∧ (p : ℝ) ≤ Y2HI then Real.log (p : ℝ) else 0) +
          (∑ p ∈ Nat.primesLE q, if (p : ℝ) ≤ Y3HI then Real.log (p : ℝ) + (2 + Real.log (Real.log Bp)) else 0) :=
        Finset.sum_add_distrib
    _ ≤ (Chebyshev.theta Y2HI - Chebyshev.theta (Real.sqrt A)) + Y3HI * (4 + Real.log (Real.log Bp)) := by
        linarith

/-- Unified CA Robin margin theorem: for CA `N ≥ 720720` with `q = N.greatestPrimeFactor ≥ 100000`
and any cutoff `Y2HI` satisfying `√(2*(q'+1)) ≤ Y2HI ≤ q`, if
`concavity(q, log N) + mertensPsiTailUB q < (1/2 - 1/(3*(Y2HI - 1))) * ∑_{Y2HI < p ≤ q} 1/p²`,
then `N.robinQuotient < Real.exp Real.eulerMascheroniConstant`. -/
theorem ca_robinQuotient_lt_exp_gamma_of_margin (hRH : RiemannHypothesis) {N : ℕ}
    (hca : N.IsColossallyAbundant) (hN : 720720 ≤ N)
    (hq_100k : 100000 ≤ N.greatestPrimeFactor) {Y2HI : ℝ}
    (hY2 : Real.sqrt (2 * ((Nat.nextPrime N.greatestPrimeFactor : ℝ) + 1)) ≤ Y2HI)
    (_hY2_lt : Y2HI ≤ (N.greatestPrimeFactor : ℝ))
    (hmargin :
      (1 / 2 : ℝ) * (Real.log (N : ℝ) - (N.greatestPrimeFactor : ℝ)) ^ 2 *
          mertensWeight (min (N.greatestPrimeFactor : ℝ) (Real.log (N : ℝ))) +
        mertensPsiTailUB (N.greatestPrimeFactor : ℝ) <
      (1 / 2 - 1 / (3 * (Y2HI - 1))) *
        ∑ p ∈ (Nat.primesLE N.greatestPrimeFactor).filter (fun p : ℕ ↦ Y2HI < (p : ℝ)),
          1 / (p : ℝ) ^ 2) :
    N.robinQuotient < Real.exp Real.eulerMascheroniConstant := by
  have hN2 : 2 ≤ N := by omega
  have hN3 : 3 ≤ N := by omega
  set q := N.greatestPrimeFactor
  set q' := Nat.nextPrime q
  have hq_r : (100000 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_100k
  have hlogN_ge_psi : Chebyshev.psi (q : ℝ) ≤ Real.log (N : ℝ) := psi_le_log_of_ca hca hN2
  have hlogN_gt1 : 1 < Real.log (N : ℝ) := by
    have hN_r : (720720 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlog_log_N : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_gt1
  have hid := ca_miracle_identity hRH hca hN
  have hconcav := concavity_error_le_half (x := (q : ℝ)) (u := Real.log (N : ℝ))
    (by linarith) hlogN_gt1
  have htail_le := (abs_le.mp (abs_mertensPsiTail_le_of_rh hRH (q := (q : ℝ)) (by linarith))).1
  have hsum_le : ∑ p ∈ Nat.primesLE q, caMiracleTerm N p ≤
      -((1 / 2 - 1 / (3 * (Y2HI - 1))) *
        ∑ p ∈ (Nat.primesLE q).filter (fun p : ℕ ↦ Y2HI < (p : ℝ)), 1 / (p : ℝ) ^ 2) := by
    let S := (Nat.primesLE q).filter (fun p : ℕ ↦ Y2HI < (p : ℝ))
    have hS_sub : S ⊆ Nat.primesLE q := Finset.filter_subset _ _
    rw [← Finset.sum_sdiff hS_sub]
    have hrest : ∑ p ∈ Nat.primesLE q \ S, caMiracleTerm N p ≤ 0 :=
      Finset.sum_nonpos fun p hp ↦ caMiracleTerm_nonpos hca hN2 (Finset.sdiff_subset hp)
    have hY2_ge : (20 : ℝ) ≤ Y2HI := by
      have h1 : (400 : ℝ) ≤ 2 * ((q' : ℝ) + 1) := by
        have : 100000 < q' := hq_100k.trans_lt (Nat.lt_nextPrime q)
        exact_mod_cast (by omega : 400 ≤ 2 * (q' + 1))
      have h2 : Real.sqrt 400 = 20 := by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
      linarith [Real.sqrt_le_sqrt h1]
    have hmain : ∑ p ∈ S, caMiracleTerm N p ≤
        -((1 / 2 - 1 / (3 * (Y2HI - 1))) * ∑ p ∈ S, 1 / (p : ℝ) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hp_mem : p ∈ Nat.primesLE q := hS_sub hp
      have hp_pr := (Nat.mem_primesLE.mp hp_mem).2
      have hp_gt : Y2HI < (p : ℝ) := (Finset.mem_filter.mp hp).2
      have hgt_sqrt : Real.sqrt (2 * ((q' : ℝ) + 1)) < (p : ℝ) := by linarith
      have ha1 := ca_factorization_eq_one_of_gt_sqrt_two hca hN2 hp_mem hgt_sqrt
      have hb1 : p.log q = 1 := by
        have hp2_gt : q < p ^ 2 := by
          have h1 : (2 * ((q' : ℝ) + 1)) ≤ Y2HI ^ 2 := by
            have := Real.sq_sqrt (by positivity : 0 ≤ 2 * ((q' : ℝ) + 1))
            nlinarith [Real.sqrt_nonneg (2 * ((q' : ℝ) + 1))]
          have hq_lt : (q : ℝ) < (p : ℝ) ^ 2 := by
            have : (q : ℝ) < (q' : ℝ) := by exact_mod_cast Nat.lt_nextPrime q
            nlinarith
          exact_mod_cast hq_lt
        have hp_le : p ≤ q := (Nat.mem_primesLE.mp hp_mem).1
        have h1 : 1 ≤ p.log q := Nat.log_pos hp_pr.one_lt hp_le
        have h2 : p.log q < 2 := Nat.log_lt_of_lt_pow (by omega) hp2_gt
        omega
      have hm_le := caMiracleTerm_le_of_eq_one hp_pr hb1 ha1
      have hcoeff : 1 / 2 - 1 / (3 * (Y2HI - 1)) ≤ 1 / 2 - 1 / (3 * ((p : ℝ) - 1)) := by
        have : 3 * (Y2HI - 1) ≤ 3 * ((p : ℝ) - 1) := by linarith
        have : 1 / (3 * ((p : ℝ) - 1)) ≤ 1 / (3 * (Y2HI - 1)) :=
          one_div_le_one_div_of_le (by linarith) this
        linarith
      have hdiv : -(1 / 2 - 1 / (3 * ((p : ℝ) - 1))) / (p : ℝ) ^ 2 ≤
          -((1 / 2 - 1 / (3 * (Y2HI - 1))) * (1 / (p : ℝ) ^ 2)) := by
        rw [neg_div, neg_le_neg_iff, mul_one_div]
        exact div_le_div_of_nonneg_right hcoeff (by positivity)
      exact hm_le.trans hdiv
    dsimp only [S] at hmain
    linarith
  have hlog_robin_neg : Real.log (N.abundancyIndex : ℝ) - Real.eulerMascheroniConstant -
      Real.log (Real.log (Real.log (N : ℝ))) < 0 := by
    linarith
  have hdiv_lt : (N.abundancyIndex : ℝ) / Real.log (Real.log (N : ℝ)) <
      Real.exp Real.eulerMascheroniConstant := by
    have hI_pos : 0 < (N.abundancyIndex : ℝ) := by
      exact_mod_cast Nat.abundancyIndex_pos (by omega)
    have hq_eq : Real.log ((N.abundancyIndex : ℝ) / Real.log (Real.log (N : ℝ))) <
        Real.eulerMascheroniConstant := by
      rw [Real.log_div hI_pos.ne' hlog_log_N.ne']
      linarith
    exact (Real.log_lt_iff_lt_exp (div_pos hI_pos hlog_log_N)).mp hq_eq
  rwa [Nat.robinQuotient_def]

end MathPapers.RobinLagariasDivisorBounds