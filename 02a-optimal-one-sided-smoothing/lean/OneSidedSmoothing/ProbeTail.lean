module

public import OneSidedSmoothing.ProbeContact

/-!
# Absorbing the interaction of a spectral tail with a moving test
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Regularity

def outside (p : ℝ → ℝ) (A : ℝ) := {s : ℝ | A ≤ |s|}.indicator (fun s ↦ ‖hat p s‖^2)

def envelope (p : ℝ → ℝ) (T s : ℝ) := min T |s| * ‖hat p s‖

variable {p : ℝ → ℝ} {M T A s t : ℝ} {z : ℂ}

theorem outside_nonneg (p : ℝ → ℝ) (A s : ℝ) : 0 ≤ outside p A s :=
  indicator_nonneg (fun _ _ ↦ sq_nonneg _) _

theorem outside_int (hp : Window p) (A : ℝ) : Integrable (outside p A) :=
  hp.hat_two.norm.integrable_sq.indicator (measurableSet_le measurable_const (continuous_abs.measurable))

theorem tail_level (hp : Window p) :
    ∃ A : ℝ, 2 ≤ A ∧ (∫ s, outside p A s) ≤ 1/128 := by
  have ht : Tendsto (fun A ↦ ∫ s, outside p A s) atTop (𝓝 (∫ _s : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s ↦ ‖hat p s‖^2)
      (Eventually.of_forall fun A ↦ (outside_int hp A).aestronglyMeasurable)
      (Eventually.of_forall fun A ↦ ae_of_all _ fun s ↦ ?_)
      hp.hat_two.norm.integrable_sq (ae_of_all _ fun s ↦ ?_)
    · rw [Real.norm_of_nonneg (outside_nonneg _ _ _)]
      exact indicator_le_self' (fun _ _ ↦ sq_nonneg _) s
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop |s|] with A hA
      exact (indicator_of_notMem (show s ∉ {r : ℝ | A ≤ |r|} from hA.not_ge) _).symm
  rw [integral_zero] at ht
  exact ((eventually_ge_atTop (2:ℝ)).and
    (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/128)))).exists.imp
      fun _ h ↦ ⟨h.1,le_of_lt h.2⟩

theorem probe_unit (hz : ‖z‖ ≤ 1) (t s : ℝ) : ‖hat (probe z t) s‖ ≤ 1 := by
  refine (hat_bound _ _).trans ?_
  exact (integral_mono (probe_both hz t).l1.abs flat_window.l1 (probe_bound hz t)).trans_eq
    flat_window.mass

theorem tail_estimate (hz : ‖z‖ ≤ 1) (hA : 2 ≤ A) (hT : 0 ≤ T) (hM : 0 ≤ M)
    (h : ∀ s, envelope p T s ≤ M) (t s : ℝ) :
    min T |t| * ‖errorTerm p s‖ * ‖hat (probe z t) s‖ ≤
      2*A*‖errorTerm p s‖ +
      M*(64*outside p A s + (1/4)*‖hat (probe z t) s‖^2) := by
  have ha : 0 ≤ A := by linarith
  by_cases hb : min T |t| * ‖hat (probe z t) s‖ ≤ 2*A
  · rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans
      (le_add_of_nonneg_right (by have := outside_nonneg p A s; positivity))
  have hs : |t| ≤ 2*|s| := by
    by_contra! hh
    exact hb ((mul_le_mul_of_nonneg_right (min_le_right T |t|) (norm_nonneg _)).trans
      ((probe_far hz hh.le).trans (by linarith)))
  have he : A ≤ |s| := by
    have hu := mul_le_of_le_one_right (le_min hT (abs_nonneg t)) (probe_unit hz t s)
    linarith [min_le_right T |t|]
  have hr : min T |t| ≤ 2*min T |s| := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact le_min ((min_le_left _ _).trans (by linarith))
      ((min_le_right _ _).trans hs)
  have hc : min T |t| * ‖hat p s‖ ≤ 2*M :=
    (mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h s) (by norm_num))
  have hd : ‖errorTerm p s‖ ≤ 4*‖hat p s‖^2 := quadratic_error _
  rw [outside,indicator_of_mem (show s ∈ {s : ℝ | A ≤ |s|} from he)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
    (le_min hT (abs_nonneg t))) (norm_nonneg (hat (probe z t) s))).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right hc (mul_nonneg (norm_nonneg (hat p s))
    (norm_nonneg (hat (probe z t) s)))
  have h₂ := mul_nonneg hM (sq_nonneg (8*‖hat p s‖-‖hat (probe z t) s‖/2))
  linarith only [h₁,h₂,mul_nonneg ha (norm_nonneg (errorTerm p s))]

end Regularity

end MathPapers.OneSidedSmoothing
