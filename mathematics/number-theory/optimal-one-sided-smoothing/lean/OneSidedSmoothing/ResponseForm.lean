module

public import OneSidedSmoothing.SineDerivative
public import OneSidedSmoothing.LogGain

/-!
# The quadratic and linear terms of the shape response
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

variable {p v : ℝ → ℝ} {t : ℝ}

def radius (p : ℝ → ℝ) (t : ℝ) := ‖charFun (law (smooth p)) t‖

def factor (p : ℝ → ℝ) (t : ℝ) := t/(2 * radius p t)

def form (p v : ℝ → ℝ) (t : ℝ) :=
  factor p t * transverse (hat p t) (hat v t)^2

def Q (p v : ℝ → ℝ) := ∫ t in Ioi 0, form p v t

def forcing (p v : ℝ → ℝ) (t : ℝ) := log t * linearTerm p v t

def ell (p v : ℝ → ℝ) := ∫ t in Ioi 0, forcing p v t

/-- Zero extension is part of the Sobolev condition. -/
structure Direction (v : ℝ → ℝ) : Prop extends Tangent v where
  jet : Integrable (jetWeight v)

theorem chord_floor (hp : Best p) (ht : 0 < t) :
    1 ≤ 420*(1+t)*radius p t := by
  have hh : ‖1-hat p t‖ ≤ t * radius p t := by
    rw [hp.1.modulus ht, mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg ht.le (norm_nonneg _)) hp.1.first_le
  have hn : 0 ≤ radius p t := norm_nonneg _
  rcases le_total t 2 with h|h
  · have hs : 1 ≤ 420*radius p t := by
      apply le_of_mul_le_mul_left _ ht
      linarith only [hh,hp.chord_pos ht.le h]
    linarith only [hs,mul_nonneg ht.le hn]
  · have hs := hp.chord_large (t := t) (by rwa [abs_of_pos ht])
    linarith only [hs,hh,hn]

theorem radius_pos (hp : Best p) (ht : 0 < t) : 0 < radius p t := by
  have h := chord_floor hp ht
  exact pos_of_mul_pos_right (zero_lt_one.trans_le h) (by positivity)

theorem factor_nonneg (p : ℝ → ℝ) (ht : 0 < t) : 0 ≤ factor p t :=
  div_nonneg ht.le (mul_nonneg (by norm_num) (norm_nonneg _))

theorem factor_bounds (hp : Best p) (ht : 0 < t) :
    t^2 ≤ 560 * factor p t ∧ factor p t ≤ 420*(1+t^2) := by
  have hn := radius_pos hp ht
  have hu : t*radius p t ≤ 280 := by
    have hh := hp.1.modulus ht
    have he := norm_sub_le (1:ℂ) (hat p t)
    rw [norm_one,hh] at he
    have ht' := mul_le_mul_of_nonneg_right hp.first_lower (mul_nonneg ht.le hn.le)
    unfold radius at *
    linarith only [he,ht',hp.1.hat_le t]
  unfold factor
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < 2 * radius p t),
    div_le_iff₀ (by positivity : 0 < 2 * radius p t)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hu ht.le]
  · linarith only [mul_le_mul_of_nonneg_left (chord_floor hp ht) ht.le,
      mul_le_mul_of_nonneg_right (show t*(1+t) ≤ 2*(1+t^2) by
        nlinarith [sq_nonneg (t-1)]) hn.le]

theorem form_nonneg (p v : ℝ → ℝ) (ht : 0 < t) :
    0 ≤ form p v t := mul_nonneg (factor_nonneg p ht) (sq_nonneg _)

theorem form_bound (hp : Best p) (v : ℝ → ℝ) (ht : 0 < t) :
    form p v t ≤ 420*(‖hat v t‖^2 + jetWeight v t) := by
  refine le_trans (mul_le_mul (factor_bounds hp ht).2
    (sq_le_sq.mpr ((transverse_bound _ _).trans (le_abs_self _))) (sq_nonneg _) (by positivity)) ?_
  unfold jetWeight
  exact le_of_eq (by ring)

theorem form_measurable (hp : Window p) (hv : Both v) : Measurable (form p v) := by
  have := hp.smooth_window.at_first.1
  have hc := continuous_hat hp.l1
  have hc' := continuous_hat hv.l1
  unfold form factor radius transverse
  fun_prop

theorem Direction.finite (hv : Direction v) (hp : Best p) :
    IntegrableOn (form p v) (Ioi 0) := by
  refine ((hv.hat_two.norm.integrable_sq.add hv.jet).const_mul 420).integrableOn.mono'
    (form_measurable hp.1 hv.toBoth).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (form_nonneg p v ht)]
  exact form_bound hp v ht

end Response

end MathPapers.OneSidedSmoothing
