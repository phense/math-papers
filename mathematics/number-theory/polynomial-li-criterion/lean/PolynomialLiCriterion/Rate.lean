-- SPDX-License-Identifier: CC-BY-4.0
module

public import PolynomialLiCriterion.Sampling
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# Sharp one-sided exponential growth

The multiplicity is visible before taking roots. The upper estimate applies at
every sufficiently large integer, including indices outside the sample.
-/

public section
noncomputable section
namespace PolynomialLi
open Filter Topology
universe u

/-- The nonnegative part is floored at one, as in the one-sided root test. -/
@[expose] def negativeRoot (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (max 1 (-f n)) ^ ((n : ℝ)⁻¹)

theorem scaled_root_limit {M C : ℝ} (hM : 0 < M) (hC : 0 < C) :
    Tendsto (fun n : ℕ ↦ (C * M^n) ^ ((n : ℝ)⁻¹)) atTop (𝓝 M) := by
  have ht : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun n : ℕ ↦ C ^ ((n : ℝ)⁻¹) * M) atTop (𝓝 M) := by
    simpa [Function.comp_def] using
      (((Real.continuousAt_const_rpow (b := 0) hC.ne').tendsto.comp ht).mul_const M)
  refine hc.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Real.mul_rpow hC.le (pow_pos hM _).le, Real.pow_rpow_inv_natCast hM.le hn.ne']

variable {ι : Type u} {w : ι → ℂ} {M : ℝ} {F : Finset ι} {a : ℕ → ℕ}

theorem Dominant.uniform_upper (h : Dominant w M F) (hw : Admissible w)
    {d : ℝ} (hd : (F.card : ℝ) < d) :
    ∀ᶠ n in atTop, |coeff w n| < d * M^n := by
  have hlim := (h.normalized hw).abs
  rw [abs_zero] at hlim
  filter_upwards [hlim.eventually_lt_const (sub_pos.mpr hd)] with n he
  have htri := abs_add_le (-coeff w n / M^n - signal w M F n) (signal w M F n)
  rw [sub_add_cancel, abs_div, abs_neg, abs_of_pos (pow_pos h.pos _)] at htri
  apply (div_lt_iff₀ (pow_pos h.pos _)).mp
  linarith [h.abs_signal n]

/-- Every c below the multiplicity occurs with bounded gaps, while every c above
it eventually fails. This pins down the normalized one-sided limsup. -/
theorem Dominant.amplitude (h : Dominant w M F) (hw : Admissible w)
    (ha : Sampling.{u} a) :
    limsup (fun k ↦ -coeff w (a k) / M^(a k)) atTop = (F.card : ℝ) := by
  let v (k : ℕ) := -coeff w (a k) / M^(a k)
  have he (d : ℝ) (hd : (F.card : ℝ) < d) : ∀ᶠ k in atTop, |v k| < d := by
    filter_upwards [ha.grows.eventually (h.uniform_upper hw hd)] with k hk
    simpa only [v, abs_div, abs_neg, abs_of_pos (pow_pos h.pos (a k))] using
      (div_lt_iff₀ (pow_pos h.pos (a k))).mpr hk
  have hb := he _ (lt_add_one (F.card : ℝ))
  have hupper : IsBoundedUnder (· ≤ ·) atTop v :=
    isBoundedUnder_of_eventually_le (hb.mono fun _ hk ↦ (abs_lt.mp hk).2.le)
  have hlower : IsBoundedUnder (· ≥ ·) atTop v :=
    isBoundedUnder_of_eventually_ge (hb.mono fun _ hk ↦ (abs_lt.mp hk).1.le)
  apply le_antisymm
  · exact (limsup_le_iff hlower.isCoboundedUnder_le hupper).2 fun d hd ↦
      (he d hd).mono fun _ hk ↦ (abs_lt.mp hk).2
  · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ le_limsup_of_frequently_le ?_ hupper
    refine (h.bad_gaps hw ha hc).frequently.mono fun k hbad ↦ ?_
    exact (le_div_iff₀ (pow_pos h.pos _)).mpr (by linarith [hbad.2.2])

theorem Dominant.root_limsup (h : Dominant w M F) (hw : Admissible w)
    (ha : Sampling.{u} a) :
    limsup (fun k ↦ negativeRoot (coeff w) (a k)) atTop = M := by
  let v (k : ℕ) := negativeRoot (coeff w) (a k)
  let C := (F.card : ℝ) + 1
  have hc : 1 ≤ C := le_add_of_nonneg_left (Nat.cast_nonneg F.card)
  have hu (b : ℝ) (hb : M < b) : ∀ᶠ k in atTop, v k < b := by
    have hc' : (F.card : ℝ) < C := lt_add_one _
    have ht := (scaled_root_limit h.pos (zero_lt_one.trans_le hc)).comp ha.grows
    filter_upwards [ht.eventually_lt_const hb,ha.grows.eventually (h.uniform_upper hw hc')]
      with k hlim he
    refine lt_of_le_of_lt ?_ hlim
    have hone : 1 ≤ C * M^(a k) := one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ h.large.le)
    exact Real.rpow_le_rpow (le_trans zero_le_one (le_max_left _ _))
      (max_le hone ((neg_le_abs _).trans he.le)) (by positivity)
  have hbd : IsBoundedUnder (· ≤ ·) atTop v :=
    isBoundedUnder_of_eventually_le ((hu _ (lt_add_one M)).mono fun _ h' ↦ h'.le)
  have hnon (k : ℕ) : 0 ≤ v k :=
    Real.rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  apply le_antisymm
  · exact (limsup_le_iff (isCoboundedUnder_le_of_le atTop hnon) hbd).2 hu
  · refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ le_limsup_of_frequently_le ?_ hbd
    have ht := (scaled_root_limit h.pos (by norm_num : (0 : ℝ) < 1 / 2)).comp ha.grows
    refine ((h.bad_gaps hw ha h.half_lt).frequently.and_eventually
      (ht.eventually_const_lt hb)).mono ?_
    rintro k ⟨hbad,hlim⟩
    refine le_trans hlim.le ?_
    have hp := pow_pos h.pos (a k)
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    exact le_trans (by linarith [hbad.2.2] : 1 / 2 * M^(a k) ≤ -coeff w (a k)) (le_max_right _ _)

/-- The quantitative conclusions for a real sequence. -/
structure Failure (f : ℕ → ℝ) (a : ℕ → ℕ) (M : ℝ) (D : ℕ) : Prop where
  gaps : ∀ c : ℝ, c < D → BoundedGaps (Bad f a M c)
  density : ∀ c : ℝ, c < D → 0 < lowerDensity (Bad f a M c)
  amplitude : limsup (fun k ↦ -f (a k) / M^(a k)) atTop = (D : ℝ)
  rate : limsup (fun k ↦ negativeRoot f (a k)) atTop = M

theorem Dominant.failure (h : Dominant w M F) (hw : Admissible w)
    (ha : Sampling.{u} a) : Failure (coeff w) a M F.card :=
  ⟨fun _ hc ↦ h.bad_gaps hw ha hc,fun _ hc ↦ h.bad_density hw ha hc,
    h.amplitude hw ha,h.root_limsup hw ha⟩

end PolynomialLi
