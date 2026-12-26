module

public import VonKochPrimeError.ChangeRates
public import VonKochPrimeError.Observation
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSums
import PaperLib.NumberTheory.RiemannHypothesis.VonKoch

/-!
# An unconditional transfer between observations and prime errors

In the forward direction the elementary integral of the assumed
error suffices. For the converse the observation first excludes
zeros. The explicit formula for the first integral then costs no
logarithms, so the transfer retains a little-o improvement.
-/

@[expose] public section
open Real Set Filter Chebyshev Asymptotics
open scoped Topology Interval

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

private lemma relative_estimate {x T C : ℝ} (hx : 200000000 ≤ x) (hT : √x ≤ T)
    (hi : |(∫ u in (0:ℝ)..x, psi u) - x^2/2| ≤ C * (T*x)) :
    |relative x - bias x| ≤ (C+8) * (T/x) := by
  have hx₀ : 0 < x := by linarith
  have hs : 1 ≤ √x := by simpa using sqrt_le_sqrt (show 1 ≤ x by linarith)
  have he : x^2 * (relative x - bias x) = x*(psi x - theta x) + theta x +
      ((∫ t in (0:ℝ)..x, theta t) - x^2/2) := by
    rw [relative,bias,moment_eq hx₀.le]
    field_simp
    ring
  have ht := (theta_le_log4_mul_x hx₀.le).trans (mul_le_mul_of_nonneg_right
    (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)] : log 4 ≤ 3) hx₀.le)
  have hv := mul_le_mul_of_nonneg_left hT hx₀.le
  have hu := mul_le_mul_of_nonneg_left
    (ExplicitPrimeAbundancy.psi_sub_theta_le_two_point_two_sqrt (by linarith : 750000 ≤ x))
      hx₀.le
  have hn := mul_le_mul_of_nonneg_left (theta_le_psi x) hx₀.le
  obtain ⟨hl,hr⟩ := integrated_bias hx
  have hh := abs_le.mp hi
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hx₀)
  rw [← abs_of_pos (sq_pos_of_pos hx₀),← abs_mul,abs_of_pos (sq_pos_of_pos hx₀),he,
    show x^2 * ((C+8)*(T/x)) = (C+8)*(T*x) by field_simp,abs_le]
  constructor <;> linarith [theta_nonneg x,le_mul_of_one_le_right hx₀.le hs]

/-- An elementary integral estimate from an eventual pointwise bound.
Only monotonicity of the majorant is used above the finite cutoff. -/
theorem integral_of_psi_big {β k : ℝ} (hl : 1/2 ≤ β) (hk : 0 ≤ k)
    (h : (fun x => psi x - x) =O[atTop] errorScale β k) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in atTop,
      |(∫ u in (0:ℝ)..x, psi u) - x^2/2| ≤ B * (errorScale β k x * x) := by
  obtain ⟨C,hC,hc⟩ := h.exists_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hc.bound.and (eventually_gt_atTop 1))
  have hn := (hN N le_rfl).2
  have hn₀ : 0 < N := by linarith
  let B := C + (psi N + N)
  have hp := psi_nonneg N
  refine ⟨B,by unfold B; positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with x hx hx'
  have hx₀ : 0 < x := hn₀.trans_le hx
  have hg : 1 ≤ errorScale β k x := one_le_mul_of_one_le_of_one_le
    (one_le_rpow (hn.le.trans hx) (by linarith)) (one_le_rpow hx' hk)
  have hh (t : ℝ) (ht : t ∈ Ι (0:ℝ) x) : ‖psi t - t‖ ≤ B * errorScale β k x := by
    rw [uIoc_of_le hx₀.le] at ht
    rcases le_total N t with h|h
    · have h₀ : 1 < t := hn.trans_le h
      have ht₀ := hn₀.trans_le h
      have ht' := log_pos h₀
      refine (hN t h).1.trans ?_
      rw [Real.norm_eq_abs,abs_of_pos (by unfold errorScale; positivity)]
      have hc' : C ≤ B := le_add_of_nonneg_right (by positivity)
      have hβ : 0 ≤ β := by linarith
      unfold errorScale
      gcongr <;> exact ht.2
    · rw [Real.norm_eq_abs]
      refine le_trans ?_ (le_mul_of_one_le_right (by unfold B; positivity : 0 ≤ B) hg)
      rw [abs_le]
      unfold B
      constructor <;> linarith [psi_mono h,psi_nonneg t,ht.1]
  have hu := intervalIntegral.norm_integral_le_of_norm_le_const hh
  rw [intervalIntegral.integral_sub (g := fun t : ℝ => t) psi_mono.intervalIntegrable
    (continuous_id.intervalIntegrable _ _),integral_id,Real.norm_eq_abs,sub_zero,
    abs_of_pos hx₀,zero_pow (by decide : (2:ℕ) ≠ 0)] at hu
  simpa only [zero_div,sub_zero,mul_assoc] using hu

variable {q a β k : ℝ} {F : ℝ → ℝ}

private lemma relative_iff (C β k : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖relative x‖ ≤ C * ‖stripScale β k x‖ ↔ ‖psi x - x‖ ≤ C * ‖errorScale β k x‖ := by
  rw [relative,strip_eq hx,norm_div,norm_div,← mul_div_assoc,
    div_le_div_iff_of_pos_right (norm_pos_iff.mpr hx.ne')]

theorem relative_big (β k : ℝ) : relative =O[atTop] stripScale β k ↔
    (fun x => psi x - x) =O[atTop] errorScale β k := by
  rw [isBigO_iff,isBigO_iff]
  exact exists_congr fun C => eventually_congr
    ((eventually_gt_atTop 0).mono fun _ hx => relative_iff C β k hx)

theorem relative_little (β k : ℝ) : relative =o[atTop] stripScale β k ↔
    (fun x => psi x - x) =o[atTop] errorScale β k := by
  rw [isLittleO_iff,isLittleO_iff]
  exact forall_congr' fun C => forall_congr' fun _ => eventually_congr
    ((eventually_gt_atTop 0).mono fun _ hx => relative_iff C β k hx)

private lemma elementary_residual (hl : 1/2 ≤ β) (hk : 0 ≤ k)
    (h : (fun x => psi x - x) =O[atTop] errorScale β k) :
    (fun x => relative x - bias x) =O[atTop] stripScale β k := by
  obtain ⟨B,hB,hb⟩ := integral_of_psi_big hl hk h
  refine IsBigO.of_bound (B+8) ?_
  filter_upwards [hb,eventually_ge_atTop 200000000,tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with x he hx hx'
  have hx₀ : 0 < x := by linarith
  have ht : √x ≤ errorScale β k x := by
    rw [sqrt_eq_rpow,errorScale]
    exact (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) hl).trans
      (le_mul_of_one_le_right (by positivity) (one_le_rpow hx' hk))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (strip_pos (by linarith)),strip_eq hx₀]
  exact relative_estimate hx ht he

/-- A zero-free half-plane removes all logarithms from the residual. -/
theorem strip_residual (hl : 1/2 ≤ β) (h : QuasiRiemannHypothesis β) :
    (fun x => relative x - bias x) =O[atTop] (fun x : ℝ => x^(β-1)) := by
  obtain ⟨B,hB,hb⟩ := strip_primitive
  refine IsBigO.of_bound (B+8) ?_
  filter_upwards [eventually_ge_atTop 200000000] with x hx
  have hx₀ : 0 < x := by linarith
  have ht : √x ≤ x^β := by
    rw [sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_le (by linarith) hl
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < x^(β-1)),rpow_sub_one hx₀.ne']
  exact relative_estimate hx ht (hb _ (by linarith) h x (by linarith))

theorem strip_zero (hr : β < 1) (k : ℝ) : Tendsto (stripScale β k) atTop (𝓝 0) := by
  have he := (isLittleO_log_rpow_rpow_atTop k (show 0 < 1-β by linarith)).tendsto_div_nhds_zero
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [stripScale,show β-1 = -(1-β) by ring,rpow_neg hx.le,div_eq_mul_inv]

/-- The version of the forward map that does not assume any
zero-free region. -/
theorem bias_of_psi (hl : 1/2 ≤ β) (hk : 0 ≤ k)
    (h : (fun x => psi x - x) =O[atTop] errorScale β k) :
    bias =O[atTop] stripScale β k := by
  simpa using ((relative_big β k).mpr h).sub (elementary_residual hl hk h)

theorem strip_psi (hl : 1/2 ≤ β) (hr : β < 1) (h : QuasiRiemannHypothesis β) :
    (fun x => psi x - x) =O[atTop] errorScale β 2 := by
  obtain ⟨C,hC,hc⟩ := h.exists_abs_psi_sub_self_le_rpow_mul_log_sq hl hr
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hx₀ : 0 < x := by linarith
  rw [errorScale,Real.rpow_two,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ x^β * log x^2),← mul_assoc]
  exact hc x hx

theorem strip_bias_zero (hl : 1/2 ≤ β) (hr : β < 1) (h : QuasiRiemannHypothesis β) :
    Tendsto bias atTop (𝓝 0) :=
  (bias_of_psi hl (by norm_num) (strip_psi hl hr h)).trans_tendsto (strip_zero hr 2)

/-- Exact preservation of the big-O rate for every strip and each
nonnegative logarithmic power. No RH or comparison is assumed. -/
theorem Reads.big_iff (hF : Reads q F) (hq : 1 < q) (hl : 1/2 ≤ β) (hr : β < 1)
    (hk : 0 ≤ k) :
    F =O[atTop] stripScale β k ↔ (fun x => psi x - x) =O[atTop] errorScale β k := by
  constructor
  · intro h
    have H := hF.quasi hq hl hk h
    have hb := (difference_big_iff hq (strip_contracts hq hr k)
      (strip_bias_zero hl hr H)).mp ((hF.big hl hk).mp h)
    apply (relative_big β k).mp
    simpa using ((strip_residual hl H).trans (strip_simple hk)).add hb
  · intro h
    have hb := bias_of_psi hl hk h
    apply (hF.big hl hk).mpr
    exact (difference_big_iff hq (strip_contracts hq hr k)
      (hb.trans_tendsto (strip_zero hr k))).mpr hb

theorem Reads.little_iff (hF : Reads q F) (hq : 1 < q) (hl : 1/2 ≤ β) (hr : β < 1)
    (hk : 0 < k) :
    F =o[atTop] stripScale β k ↔ (fun x => psi x - x) =o[atTop] errorScale β k := by
  by_cases H : QuasiRiemannHypothesis β
  · rw [hF.little hl hk,difference_little_iff hq (strip_contracts hq hr k)
      (strip_bias_zero hl hr H),← relative_little β k]
    have he := (strip_residual hl H).trans_isLittleO (strip_little hk)
    constructor
    · intro h
      simpa using he.add h
    · intro h
      simpa using h.sub he
  · have hh := hF.big_iff hq hl hr hk.le
    exact ⟨fun h => False.elim (H (hF.quasi hq hl hk.le h.isBigO)),
      fun h => False.elim (H (hF.quasi hq hl hk.le (hh.mpr h.isBigO)))⟩

/-- Either one-sided estimate at logarithmic order two is equivalent
to the full two-sided half-plane condition. -/
theorem Reads.one_sided_iff (hF : Reads q F) (hq : 1 < q) (ha : a ≠ 0)
    (hl : 1/2 ≤ β) (hr : β < 1) :
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ x in atTop, a * F x ≤ C * stripScale β 2 x) ↔
      QuasiRiemannHypothesis β := by
  constructor
  · rintro ⟨C,hC,h⟩
    exact hF.strip hq ha hl (by norm_num) hC h
  · intro h
    obtain ⟨C,hC,hc⟩ := ((hF.big_iff hq hl hr (by norm_num)).mpr (strip_psi hl hr h)).exists_pos
    refine ⟨|a| * C,mul_pos (abs_pos.mpr ha) hC,?_⟩
    filter_upwards [hc.bound,eventually_gt_atTop 1] with x hx hx'
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (strip_pos hx')] at hx
    refine (le_abs_self _).trans ?_
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

end
end MathPapers.VonKochPrimeError.Single
