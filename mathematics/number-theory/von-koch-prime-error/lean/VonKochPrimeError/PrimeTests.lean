module

public import LindelofHypothesis.ArithmeticAverage
public import VonKochPrimeError.Criterion

/-!
# Detecting individual zeta zeros with sparse prime tests

A single exponent J already excludes visible zeros beyond a vertical line.
For different exponents the base, the finite measure and the successful
scales may all vary. A covering condition on the multipliers then suffices.
-/

@[expose] public section

open Filter Real
open MathPapers.LindelofHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace MathPapers.VonKochPrimeError
noncomputable section

variable {ι : Type*} [Fintype ι] {D : DilationMix ι} {J q : ℕ} {z : ℂ}

/-- At one exponent a pole further right than the margin must disappear.
The residue is nonzero even at a multiple zero. -/
theorem mask_eq_zero_at (hq : 1 < q) (hJ : 1 < J) (test : PassesAt D q J)
    (hl : comparisonExponent J < z.re) (hr : z.re < 1)
    (hz : riemannZeta z = 0) : primeMask D z = 0 :=
  mask_eq_zero_of_rate hq (by omega) (comparison_exponent_range hJ).1.le
    (passesAt_iff_rate.mp test) hl hr hz

/-- Each point in the open right strip only needs a visible test at one
sufficiently large exponent. The number of shifts is allowed to vary. -/
theorem rh_of_cover (cover : ∀ z : ℂ, 1/2 < z.re → z.re < 1 →
    ∃ (J q n : ℕ) (D : DilationMix (Fin n)), 1 < q ∧ 1 < J ∧
      comparisonExponent J < z.re ∧ PassesAt D q J ∧ primeMask D z ≠ 0) :
    RiemannHypothesis := by
  refine riemannHypothesis_iff_ne_zero_of_half_lt_re.mpr fun z hl _ => ?_
  rcases le_or_gt 1 z.re with hu|hr
  · exact riemannZeta_ne_zero_of_one_le_re hu
  obtain ⟨J,q,n,D,hq,hJ,hz,ht,hm⟩ := cover z hl hr
  exact fun h => hm (mask_eq_zero_at hq hJ ht hz hr h)

/-- A fixed average passing on an unbounded sequence of exponents can
miss only zeros on its multiplier's zero set. -/
theorem mask_eq_zero (hq : 1 < q) (test : AveragedPrimeTest D q)
    (hl : 1/2 < z.re) (hr : z.re < 1) (hz : riemannZeta z = 0) :
    primeMask D z = 0 := by
  obtain ⟨J,hJ,hj,h0⟩ := (test.and_eventually ((eventually_gt_atTop 1).and
    (comparison_exponent_limit.eventually (gt_mem_nhds hl)))).exists
  exact mask_eq_zero_at hq hj hJ h0 hr hz

/-- Any family of fixed tests with no common blind spot suffices.
The bases and the sparse sets of successful scales can be different. -/
theorem rh_of_separating_tests (h : ∀ z : ℂ, 1/2 < z.re → z.re < 1 →
    ∃ (q : ℕ) (D : DilationMix ι), 1 < q ∧ AveragedPrimeTest D q ∧ primeMask D z ≠ 0) :
    RiemannHypothesis := by
  refine riemannHypothesis_iff_ne_zero_of_half_lt_re.mpr fun z hl _ => ?_
  rcases le_or_gt 1 z.re with hu|hr
  · exact riemannZeta_ne_zero_of_one_le_re hu
  obtain ⟨q,D,hq,ht,hm⟩ := h z hl hr
  exact fun hzero => hm (mask_eq_zero hq ht hl hr hzero)

/-- One genuine two-point average suffices for zero exclusion. -/
theorem rh_of_pair_test {d : ℝ} (hq : 1 < q)
    (test : AveragedPrimeTest (pairAverage d) q) : RiemannHypothesis :=
  rh_of_separating_tests (ι := Bool) fun _ _ hr => ⟨q, _, hq, test, pair_visible d hr⟩

/-- Use a fixed pair of dilations 1 and 2, at powers of one sufficiently
large prime. This uses the comparison proofs from Paper 01, not Lindelöf. -/
theorem rh_from_prime_sums : RiemannHypothesis := by
  obtain ⟨q,hq,hp⟩ := Nat.exists_infinite_primes 1000000
  exact rh_of_pair_test (d := log 2) hp.one_lt (averaged_prime_test _ hp hq)


/-- Consequence at every power, with a uniform dilation. The window,
the averaging measure and even the period can be selected afterwards. -/
theorem uniform_prime_sums {J : ℕ} (hJ : 0 < J) (k : ℝ) (hk : 0 < k)
    {K : ℝ} (hK : -(edge J+k^2*J)/2 < K) :
    ∀ᶠ b : ℕ in atTop, ∀ H, RegularH b (b^J) k H →
      ∃ s ∈ H.carrier, ∀ P : ℝ, 0 < P → P ≤ log b → ∀ W, LogWindow P W →
        primeSample W (log (Xval b (b^J))) (log s) (log b / 2) <
          P + exp (K*log b) := by
  have h := quasiRiemannHypothesis_half_iff.mpr rh_from_prime_sums
  have ht : ThetaBound (1/2) := h.exists_abs_theta_sub_self_le_rpow_mul_log_sq le_rfl (by norm_num)
  exact uniform_recovery hJ (by norm_num : (1:ℝ)/2 < 1)
    (ht.primeError (by norm_num)) hk (by linarith)

/-- At the critical exponent every fixed distribution passes eventually.
Neither primality nor a lower bound beyond q ≥ 2 is needed. -/
theorem all_averages_pass (D : DilationMix ι) (hq : 1 < q) (hJ : 0 < J) :
    EventuallyPassesRate D q J (1/2) :=
  eventual_of_quasi D hq hJ le_rfl (by norm_num)
    (quasiRiemannHypothesis_half_iff.mpr rh_from_prime_sums)

end
end MathPapers.VonKochPrimeError
