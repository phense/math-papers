module

public import VonKochPrimeError.SquareRecovery
public import VonKochPrimeError.PrimeRates
public import VonKochPrimeError.AbelRates
public import VonKochPrimeError.SingleCriterion
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSums

/-!
# A single sequence of squares characterizes pointwise prime estimates

One triple per point suffices to test a uniform rate. One sign at
logarithmic order two suffices to detect the whole open half-plane.
These equivalences use neither the arithmetic comparison nor RH.
-/

@[expose] public section
open Real Set Filter Chebyshev Asymptotics
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

variable {q a β k M : ℝ} {F : ℝ → ℝ} {U : ℕ → ℝ}

theorem square_reads (hq : 1 < q) (hM : 0 ≤ M) (h : Accurate q M U) :
    Reads q (squareRead U) := by
  obtain ⟨B,hB,hb⟩ := accurate_bound
  refine IsBigO.of_bound (B*(1+√q)+256*M) ?_
  filter_upwards [eventually_ge_atTop 9,eventually_ge_atTop q] with x hx hx'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 1/√x),
    ← mul_div_assoc,mul_one]
  exact hb hq hM h hx hx'

lemma prime_power_cost :
    (fun x => psi x - theta x) =O[atTop] (fun x => √x) := by
  refine IsBigO.of_bound (22/10) ?_
  filter_upwards [eventually_ge_atTop 750000] with x hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (theta_le_psi x)),
    abs_of_nonneg (sqrt_nonneg _)]
  linarith [ExplicitPrimeAbundancy.psi_sub_theta_le_two_point_two_sqrt hx]

private lemma sqrt_big (hl : 1/2 ≤ β) :
    (fun x => √x) =O[atTop] (fun x : ℝ => x^β) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hp : 0 < x := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),abs_of_pos (by positivity),
    one_mul,sqrt_eq_rpow]
  exact rpow_le_rpow_of_exponent_le hx hl

private lemma power_big (β : ℝ) (hk : 0 ≤ k) :
    (fun x : ℝ => x^β) =O[atTop] errorScale β k := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with x hx hl
  have hp : 0 < x := by linarith
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (error_pos hx),one_mul,
    abs_of_pos (by positivity),errorScale]
  exact le_mul_of_one_le_right (by positivity) (one_le_rpow hl hk)

private lemma power_little (β : ℝ) (hk : 0 < k) :
    (fun x : ℝ => x^β) =o[atTop] errorScale β k := by
  refine IsLittleO.of_bound fun C hC => ?_
  have ht := (tendsto_rpow_atTop hk).comp tendsto_log_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (1/C)),eventually_gt_atTop 1] with x hh hx
  have hx₀ : 0 < x := by linarith
  have hu : 1 ≤ C * log x ^ k := by rw [mul_comm]; exact (div_le_iff₀ hC).mp hh
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (error_pos hx),
    abs_of_pos (by positivity),errorScale,mul_left_comm]
  exact le_mul_of_one_le_right (by positivity) hu

theorem Reads.theta_big_iff (hF : Reads q F) (hq : 1 < q) (hl : 1/2 ≤ β) (hr : β < 1)
    (hk : 0 ≤ k) :
    F =O[atTop] stripScale β k ↔ (fun x => theta x - x) =O[atTop] errorScale β k := by
  rw [hF.big_iff hq hl hr hk]
  have hh := prime_power_cost.trans ((sqrt_big hl).trans (power_big β hk))
  constructor
  · intro h
    simpa only [sub_sub_sub_cancel_left] using h.sub hh
  · intro h
    simpa using hh.add h

theorem Reads.theta_little_iff (hF : Reads q F) (hq : 1 < q) (hl : 1/2 ≤ β) (hr : β < 1)
    (hk : 0 < k) :
    F =o[atTop] stripScale β k ↔ (fun x => theta x - x) =o[atTop] errorScale β k := by
  rw [hF.little_iff hq hl hr hk]
  have hh := (prime_power_cost.trans (sqrt_big hl)).trans_isLittleO (power_little β hk)
  constructor
  · intro h
    simpa only [sub_sub_sub_cancel_left] using h.sub hh
  · intro h
    simpa using hh.add h

theorem Reads.count_big_iff (hF : Reads q F) (hq : 1 < q) (hl : 1/2 ≤ β) (hr : β < 1)
    (hk : 0 ≤ k) (c : ℝ) :
    F =O[atTop] stripScale β k ↔
      (fun x => (⌊x⌋₊.primeCounting:ℝ) - TauCeti.Real.logIntegral x - c) =O[atTop]
        errorScale β (k-1) :=
  (hF.theta_big_iff hq hl hr hk).trans (prime_count_big_iff (by linarith) c k).symm

theorem Reads.count_little_iff (hF : Reads q F) (hq : 1 < q) (hl : 1/2 ≤ β) (hr : β < 1)
    (hk : 0 < k) (c : ℝ) :
    F =o[atTop] stripScale β k ↔
      (fun x => (⌊x⌋₊.primeCounting:ℝ) - TauCeti.Real.logIntegral x - c) =o[atTop]
        errorScale β (k-1) :=
  (hF.theta_little_iff hq hl hr hk).trans (prime_count_little_iff (by linarith) c k).symm

/-- Either one sign suffices, even for perturbed input data. -/
theorem square_iff_von_koch (hq : 1 < q) (hM : 0 ≤ M) (h : Accurate q M U) (ha : a ≠ 0) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ x in atTop, a * squareRead U x ≤ C * (log x^2 / √x)) ↔ VonKoch := by
  have he := ((square_reads hq hM h).one_sided_iff hq ha (β := 1/2) le_rfl
    (by norm_num)).trans (quasiRiemannHypothesis_half_iff.trans rh_iff_von_koch)
  refine Iff.trans ?_ he
  refine exists_congr fun C => and_congr_right fun _ => ?_
  apply eventually_congr
  filter_upwards [strip_half 2] with x hx
  rw [hx,scale,rpow_two]

end
end MathPapers.VonKochPrimeError.Single
