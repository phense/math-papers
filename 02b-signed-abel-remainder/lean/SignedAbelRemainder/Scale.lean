module

public import Mathlib.Analysis.Asymptotics.Ring
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Exponential scales in logarithmic time -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

/-- Lower endpoint in logarithmic time. -/
def b : ℝ := log 2

lemma b_pos : 0 < b := log_pos one_lt_two

def wt (r u : ℝ) : ℝ := u ^ (-r)

def scale (a r u : ℝ) : ℝ := exp (a*u) * wt r u

def speed (j : ℕ) : ℝ := 1 / (j:ℝ)

lemma speed_pos {j : ℕ} (hj : 0 < j) : 0 < speed j := by unfold speed; positivity

lemma speed_anti {j k : ℕ} (hj : 0 < j) (h : j < k) : speed k < speed j :=
  one_div_lt_one_div_of_lt (by exact_mod_cast hj) (by exact_mod_cast h)

lemma wt_pos (r : ℝ) {u : ℝ} (hu : 0 < u) : 0 < wt r u := rpow_pos_of_pos hu _

lemma wt_deriv (r : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (wt r) (-r * wt (r+1) u) u := by
  unfold wt
  rw [show -(r+1) = -r-1 by ring]
  exact Real.hasDerivAt_rpow_const (Or.inl hu.ne')

lemma wt_cont (r : ℝ) {a u : ℝ} (ha : 0 < a) (hu : a ≤ u) :
    ContinuousOn (wt r) [[a,u]] := by
  rw [uIcc_of_le hu]
  exact fun v hv ↦ (wt_deriv r (ha.trans_le hv.1)).continuousAt.continuousWithinAt

lemma scale_pos (a r : ℝ) {u : ℝ} (hu : 0 < u) : 0 < scale a r u :=
  mul_pos (exp_pos _) (wt_pos r hu)

lemma scale_top {a : ℝ} (ha : 0 < a) (r : ℝ) : Tendsto (scale a r) atTop atTop := by
  refine (tendsto_exp_mul_div_rpow_atTop r a ha).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [scale,wt,rpow_neg hx.le,div_eq_mul_inv]

lemma const_scale {a : ℝ} (ha : 0 < a) (r c : ℝ) :
    (fun _ : ℝ ↦ c) =O[atTop] scale a r := by
  refine (isLittleO_const_left.mpr (Or.inr ?_)).isBigO
  exact (scale_top ha r).congr' (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    exact (Real.norm_of_nonneg (scale_pos a r hu).le).symm)

lemma scale_gap {a d : ℝ} (had : a < d) (r s : ℝ) :
    scale a r =o[atTop] scale d s := by
  apply (isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu h
    exact ((scale_pos d s hu).ne' h).elim)).mpr
  refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s-r) (d-a) (by linarith)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  rw [show -(d-a)*u = a*u-d*u by ring, exp_sub,
    show s-r = -r- -s by ring, rpow_sub hu, scale,scale,wt,wt]
  ring

lemma scale_step (a r : ℝ) : scale a (r+1) =o[atTop] scale a r := by
  apply (isLittleO_iff_tendsto' (by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu h
    exact ((scale_pos a r hu).ne' h).elim)).mpr
  refine (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1)).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  rw [scale, scale, wt, wt, show -(r+1) = -r + -1 by ring, rpow_add hu]
  have hw := rpow_pos_of_pos hu (-r)
  field_simp

lemma scale_mono {a d : ℝ} (had : a ≤ d) (r : ℝ) :
    scale a r =O[atTop] scale d r := by
  rcases had.eq_or_lt with rfl | h
  · exact isBigO_refl _ _
  · exact (scale_gap h r r).isBigO

lemma scale_deriv (a r : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (scale a r) ((a - r/u) * scale a r u) u := by
  refine ((((hasDerivAt_id' u).const_mul a).exp).mul (wt_deriv r hu)).congr_deriv ?_
  simp only [scale,wt,show -(r+1) = -r-1 by ring,rpow_sub_one hu.ne']
  ring

/-- All integrals used below start at log 2. -/
def prim (f : ℝ → ℝ) (u : ℝ) : ℝ := ∫ v in b..u, f v

def Local (f : ℝ → ℝ) : Prop := ∀ u ≥ b, IntervalIntegrable f volume b u

lemma scale_local (a r : ℝ) : Local (scale a r) := by
  intro u hu
  exact (ContinuousOn.mul (f := fun v ↦ exp (a*v)) (by fun_prop)
    (wt_cont r b_pos hu)).intervalIntegrable

lemma prim_cont {f : ℝ → ℝ} (hf : Local f) {u : ℝ} (hu : b ≤ u) :
    ContinuousOn (prim f) (Icc b u) := by
  have h := intervalIntegral.continuousOn_primitive_interval' (hf u hu) left_mem_uIcc
  rw [uIcc_of_le hu] at h
  exact h

/-- Integrating a locally integrable error keeps its full logarithmic saving. -/
theorem prim_bound {a r : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : Local f)
    (h : f =O[atTop] scale a r) : prim f =O[atTop] scale a r := by
  obtain ⟨C,hC,hb⟩ := h.exists_pos
  obtain ⟨v,hv⟩ := eventually_atTop.1 (((eventually_ge_atTop b).and
    (eventually_ge_atTop (2*r/a))).and hb.bound)
  have hvb := (hv v le_rfl).1.1
  have hvp := b_pos.trans_le hvb
  refine IsBigO.of_bound (|prim f v| + 2*C/a) ?_
  filter_upwards [eventually_ge_atTop v, (scale_top ha r).eventually (eventually_ge_atTop 1)]
    with u hu hu1
  have hvu := hvb.trans hu
  have hfu : IntervalIntegrable f volume v u :=
    (hf u hvu).mono_set (by rw [uIcc_of_le hu,uIcc_of_le hvu]; exact Icc_subset_Icc_left hvb)
  let g := fun t ↦ 2*C/a * ((a-r/t)*scale a r t)
  have hc : ContinuousOn (scale a r) (Icc v u) :=
    fun t ht ↦ (scale_deriv a r (hvp.trans_le ht.1)).continuousAt.continuousWithinAt
  have hg : ContinuousOn g (Icc v u) := by
    have hn : ∀ t ∈ Icc v u, t ≠ 0 := fun t ht ↦ (hvp.trans_le ht.1).ne'
    exact continuousOn_const.mul ((continuousOn_const.sub
      (continuousOn_const.div continuousOn_id hn)).mul hc)
  have hgi := (show ContinuousOn g [[v,u]] by rwa [uIcc_of_le hu]).intervalIntegrable
    (μ := volume)
  have hi : (∫ t in v..u, g t) = 2*C/a * scale a r u - 2*C/a * scale a r v :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu (continuousOn_const.mul hc)
      (fun t ht ↦ (scale_deriv a r (hvp.trans ht.1)).const_mul _) hgi
  have hle : |∫ t in v..u, f t| ≤ ∫ t in v..u, g t := by
    refine (intervalIntegral.abs_integral_le_integral_abs hu).trans
      (intervalIntegral.integral_mono_on hu hfu.abs hgi ?_)
    intro t ht
    have ht0 := hvp.trans_le ht.1
    have hs := scale_pos a r ht0
    have he := (hv t ht.1).2
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hs.le] at he
    refine he.trans ?_
    unfold g
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hs.le
    have hr := (div_le_iff₀ ha).mp (hv t ht.1).1.2
    field_simp
    nlinarith
  rw [hi] at hle
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (scale_pos a r (hvp.trans_le hu)).le,
    prim, ← intervalIntegral.integral_add_adjacent_intervals (hf v hvb) hfu]
  refine (abs_add_le ..).trans ?_
  have hpos : 0 ≤ 2*C/a * scale a r v := mul_nonneg (by positivity) (scale_pos a r hvp).le
  unfold prim at *
  nlinarith [mul_le_mul_of_nonneg_left hu1 (abs_nonneg (∫ t in b..v, f t))]

end
end MathPapers.SignedAbel
