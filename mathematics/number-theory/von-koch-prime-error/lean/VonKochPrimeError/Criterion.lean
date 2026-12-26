module

public import VonKochPrimeError.Detection
public import VonKochPrimeError.Recovery

/-!
# A fixed-exponent prime criterion

For any positive J the calibrated margin detects precisely the requested
open half-plane, including when its boundary is the critical line.
This module is independent of the arithmetic proof of the prime test.
-/

@[expose] public section
open Real Filter
open scoped Topology
open MathPapers.LindelofHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace MathPapers.VonKochPrimeError
noncomputable section

variable {ι : Type*} [Fintype ι] {D : DilationMix ι} {J q : ℕ} {z : ℂ} {β : ℝ}

/-- One fixed power m = b^J, with arbitrarily large successes for each k.
The bases b need not be common to different regularity constants k. -/
def PassesAt (D : DilationMix ι) (q J : ℕ) : Prop :=
  ∀ k : ℝ, 0 < k → ∃ᶠ b : ℕ in atTop,
    ∀ H, RegularH b (b^J) k H → ¬ AveragedExcess D q b (b^J) H

/-- Equally weighted shifts zero and d. -/
def pairAverage (d : ℝ) : DilationMix Bool where
  shift j := if j then d else 0
  weight _ := 1/2
  nonneg _ := by norm_num
  total := by norm_num [Fintype.sum_bool]

/-- The two summands have distinct norms when Re z < 1 and d ≠ 0. -/
theorem pair_visible (d : ℝ) (hr : z.re < 1) : primeMask (pairAverage d) z ≠ 0 := by
  simp only [primeMask, pairAverage, Fintype.sum_bool, ite_true, Bool.false_eq_true,
    ite_false, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  push_cast
  intro h
  have he : Complex.exp (-(z - 1) * (d : ℂ)) = -1 := by linear_combination 2 * h
  have hn := congrArg norm he
  rw [Complex.norm_exp, norm_neg, norm_one, Real.exp_eq_one_iff] at hn
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.neg_re, Complex.sub_re, Complex.one_re] at hn
  have hd := (mul_eq_zero.mp hn).resolve_left (neg_ne_zero.mpr (sub_ne_zero.mpr hr.ne))
  norm_num [hd] at he

/-- Visibility is needed only strictly beyond the requested boundary. -/
def VisibleAbove (D : DilationMix ι) (β : ℝ) : Prop :=
  ∀ z : ℂ, β < z.re → z.re < 1 → primeMask D z ≠ 0

theorem pair_visible_above (d β : ℝ) : VisibleAbove (pairAverage d) β :=
  fun _ _ hr => pair_visible d hr

theorem EventuallyPassesRate.frequently (h : EventuallyPassesRate D q J β) :
    PassesRate D q J β := fun k hk => (h k hk).frequently

theorem eventual_of_quasi (D : DilationMix ι) (hq : 1 < q) (hJ : 0 < J)
    (hl : 1/2 ≤ β) (hr : β < 1) (h : QuasiRiemannHypothesis β) :
    EventuallyPassesRate D q J β := by
  have ht : ThetaBound β := h.exists_abs_theta_sub_self_le_rpow_mul_log_sq hl hr
  exact eventual_of_primeError D hq hJ hr (ht.primeError (by linarith))

theorem rate_iff_quasi (hq : 1 < q) (hJ : 0 < J) (hl : 1/2 ≤ β) (hr : β < 1)
    (vis : VisibleAbove D β) : PassesRate D q J β ↔ QuasiRiemannHypothesis β :=
  ⟨quasi_of_rate hq hJ hl vis,fun h => (eventual_of_quasi _ hq hJ hl hr h).frequently⟩

theorem rate_iff_eventual (hq : 1 < q) (hJ : 0 < J) (hl : 1/2 ≤ β) (hr : β < 1)
    (vis : VisibleAbove D β) : PassesRate D q J β ↔ EventuallyPassesRate D q J β :=
  ⟨fun h => eventual_of_quasi _ hq hJ hl hr (quasi_of_rate hq hJ hl vis h),
    EventuallyPassesRate.frequently⟩

theorem rate_iff_theta (hq : 1 < q) (hJ : 0 < J) (hl : 1/2 ≤ β) (hr : β < 1)
    (vis : VisibleAbove D β) : PassesRate D q J β ↔ ThetaBound β :=
  ⟨fun h => (quasi_of_rate hq hJ hl vis h).exists_abs_theta_sub_self_le_rpow_mul_log_sq hl hr,
    fun h => (eventual_of_primeError _ hq hJ hr (h.primeError (by linarith))).frequently⟩

theorem rate_iff_primeError (hq : 1 < q) (hJ : 0 < J) (hl : 1/2 ≤ β) (hr : β < 1)
    (vis : VisibleAbove D β) : PassesRate D q J β ↔ PrimeError β :=
  ⟨fun h => ((rate_iff_theta hq hJ hl hr vis).mp h).primeError (by linarith),
    fun h => (eventual_of_primeError _ hq hJ hr h).frequently⟩

/-- Two equally weighted shifts can even coincide. -/
theorem pair_rate_iff_rh (d : ℝ) (hq : 1 < q) (hJ : 0 < J) :
    PassesRate (pairAverage d) q J (1/2) ↔ RiemannHypothesis :=
  (rate_iff_quasi hq hJ le_rfl (by norm_num) (pair_visible_above d (1/2))).trans
    quasiRiemannHypothesis_half_iff

theorem passesAt_iff_rate :
    PassesAt D q J ↔ PassesRate D q J (comparisonExponent J) := by
  constructor
  · intro test k hk
    refine ((test k hk).and_eventually (eventually_gt_atTop 0)).mono ?_
    rintro b ⟨h,hb⟩ H hH hex
    exact h H hH ((comparison_excess hb D q J H).mp hex)
  · intro test k hk
    refine ((test k hk).and_eventually (eventually_gt_atTop 0)).mono ?_
    rintro b ⟨h,hb⟩ H hH hex
    exact h H hH ((comparison_excess hb D q J H).mpr hex)

/-- The original comparison threshold has this exact criterion at one J. -/
theorem passesAt_iff_quasi (hq : 1 < q) (hJ : 1 < J)
    (vis : VisibleAbove D (comparisonExponent J)) :
    PassesAt D q J ↔ QuasiRiemannHypothesis (comparisonExponent J) :=
  passesAt_iff_rate.trans (rate_iff_quasi hq (by omega)
    (comparison_exponent_range hJ).1.le (comparison_exponent_range hJ).2 vis)

theorem comparison_exponent_eq (J : ℕ) :
    comparisonExponent J = 1/2 + (201/4)/edge J := by
  have he := edge_pos J
  unfold comparisonExponent
  field_simp
  unfold edge
  ring

theorem comparison_exponent_limit : Tendsto comparisonExponent atTop (𝓝 (1/2)) := by
  have h : Tendsto edge atTop atTop := by
    exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by norm_num : (0:ℝ) < 2))
  simp_rw [funext comparison_exponent_eq]
  simpa using (tendsto_const_nhds (x := (1:ℝ)/2) (f := (atTop : Filter ℕ))).add
    ((tendsto_const_nhds (x := (201:ℝ)/4)).div_atTop h)

end
end MathPapers.VonKochPrimeError
