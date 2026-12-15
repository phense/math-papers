module

public import OneSidedSmoothing.Growth
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The exterior deficit and a mean-preserving truncation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

variable {p u : ℝ → ℝ} {ν μ : Measure ℝ}

theorem Window.first_le (hp : Window p) : first p ≤ 1 := by
  refine (integral_mono hp.moment_integrable hp.l1 fun x ↦ ?_).trans_eq hp.mass
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · exact mul_le_of_le_one_left (hp.nn x) hx.2.le
  · simp [hp.off x hx]

theorem surv_le_one (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) : surv ν x ≤ 1 := by
  by_cases hx : x ∈ Ioi (0 : ℝ)
  · rw [surv, indicator_of_mem hx]
    exact measureReal_le_one
  · rw [surv, indicator_of_notMem hx]
    exact zero_le_one

/-- Move the lost mass back uniformly to the interior. -/
def removed (u : ℝ → ℝ) := exterior u - (fun x ↦ outsideMass u * flat x)

theorem Variation.exterior_both (hu : Variation ν μ u) : Both (exterior u) :=
  ⟨hu.l1.indicator measurableSet_Ici, hu.both.l2.indicator measurableSet_Ici.nullMeasurableSet⟩

theorem Variation.removed_both (hu : Variation ν μ u) : Both (removed u) :=
  hu.exterior_both.sub ⟨flat_window.l1.const_mul _,flat_window.l2.const_mul _⟩

theorem Variation.outside_bounds (hu : Variation ν (law (smooth p)) u) (hp : Window p)
    (hn : LawAt ν (first (smooth p))) : outsideMass u ∈ Icc (0 : ℝ) 1 := by
  have he := hu.exterior_bounds hp
  refine ⟨integral_nonneg_of_ae (he.mono fun _ hx ↦ hx.1),
    (integral_mono_ae hu.exterior_both.l1 hn.surv_integrable (he.mono fun _ hx ↦ hx.2)).trans ?_⟩
  rw [hn.surv_integral]
  exact hp.smooth_window.first_le

theorem Variation.truncate (hu : Variation ν (law (smooth p)) u) (hp : Window p)
    (hn : LawAt ν (first (smooth p))) : Tangent (u - removed u) := by
  refine ⟨hu.both.sub hu.removed_both, fun x hx ↦ ?_, ?_⟩
  · rcases le_or_gt x 0 with h | h
    · simp [removed, exterior, flat_window.off x hx, hu.left x h, Set.indicator]
    · have h' : x ∈ Ici (1 : ℝ) := le_of_not_gt fun hy ↦ hx ⟨h,hy⟩
      simp [removed, exterior, h', flat_window.off x hx]
  · simp only [Pi.sub_apply, integral_sub hu.l1 hu.removed_both.l1,
      hu.integral hn hp.smooth_window.at_first, sub_self]
    simp only [removed, Pi.sub_apply,
      integral_sub hu.exterior_both.l1 (flat_window.l1.const_mul _), integral_const_mul,
      flat_window.mass, mul_one, outsideMass, sub_self]

theorem Variation.removed_estimates (hu : Variation ν (law (smooth p)) u) (hp : Window p)
    (hn : LawAt ν (first (smooth p))) :
    (∫ x, |removed u x|) ≤ 2 * outsideMass u ∧ squareMass (removed u) ≤ 2 * outsideMass u := by
  have := hn.1
  obtain ⟨ht, ht'⟩ := hu.outside_bounds hp hn
  have hi : Integrable (fun x ↦ exterior u x + outsideMass u * flat x) :=
    hu.exterior_both.l1.add (flat_window.l1.const_mul _)
  have he : (∫ x, exterior u x + outsideMass u * flat x) = 2 * outsideMass u := by
    rw [integral_add hu.exterior_both.l1 (flat_window.l1.const_mul _),integral_const_mul,
      flat_window.mass,mul_one,two_mul]
    rfl
  have hh : ∀ᵐ x, |removed u x| ≤ exterior u x + outsideMass u * flat x ∧
      removed u x ^ 2 ≤ exterior u x + outsideMass u * flat x := by
    filter_upwards [hu.exterior_bounds hp] with x hx
    have hl := hx.2.trans (surv_le_one ν x)
    have hf : 0 ≤ outsideMass u * flat x := mul_nonneg ht (flat_window.nn _)
    have h' : outsideMass u * flat x ≤ 1 := by
      by_cases h : x ∈ Ioo (0 : ℝ) 1
      · rwa [flat, indicator_of_mem h, mul_one]
      · simp [flat_window.off x h]
    simp only [removed,Pi.sub_apply,abs_le]
    constructor
    · constructor <;> linarith [hx.1]
    · nlinarith [hx.1]
  exact ⟨(integral_mono_ae hu.removed_both.l1.abs hi (hh.mono fun _ hx ↦ hx.1)).trans_eq he,
    (integral_mono_ae hu.removed_both.l2.integrable_sq hi (hh.mono fun _ hx ↦ hx.2)).trans_eq he⟩

theorem Best.exterior_gap (h : Best p) (hu : Variation ν (law (smooth p)) u)
    (hn : LawAt ν (first (smooth p))) (fn : FiniteCost ν) :
    outsideMass u ≤ 50 * (J ν - J (law (smooth p))) := by
  have hd : 0 ≤ ∫ t in Ioi 0, defect p ν t :=
    setIntegral_nonneg measurableSet_Ioi (fun _ ht ↦ defect_nonneg p ν ht)
  have hh := h.free_dual hu hn fn
  have hl := (hu.outside_bounds h.1 hn).1
  linarith [mul_le_mul_of_nonneg_right pi_gt_three.le hl]

/-- The Lagrange multiplier of the mean constraint is fixed by scaling. -/
theorem Best.level_identity (h : Best p) : π * level p * first (smooth p) = 1 := by
  let c := π * level p * first (smooth p)
  have he : IsLocalMin (fun s : ℝ ↦ c*(s-1)-log s) 1 := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with s hs
    have hs' : 0 < s := hs
    have hm := h.1.smooth_window
    have hn := hm.at_first.dilate hs'
    obtain ⟨fn,hJ⟩ := finiteCost_dilate_and_value hs' hm.finite
    obtain ⟨v,hv⟩ := variation_exists hn hm.at_first fn hm.finite
    have hg := h.free_dual hv hn fn
    have hd : 0 ≤ ∫ t in Ioi 0, defect p (dilate s (law (smooth p))) t :=
      setIntegral_nonneg measurableSet_Ioi (fun _ ht ↦ defect_nonneg p _ ht)
    have ht : 0 ≤ outsideMass v :=
      integral_nonneg_of_ae ((hv.exterior_bounds h.1).mono fun _ hx ↦ hx.1)
    rw [hJ] at hg
    dsimp only [c]
    rw [log_one]
    linarith [mul_nonneg pi_pos.le ht]
  have hder := (((hasDerivAt_id' (1 : ℝ)).sub_const 1).const_mul c).sub
    (hasDerivAt_log one_ne_zero)
  have hzero := he.hasDerivAt_eq_zero hder
  simpa only [c, mul_one, inv_one, sub_eq_zero] using hzero

end MathPapers.OneSidedSmoothing
