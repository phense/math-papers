module

public import OneSidedSmoothing.Dual

/-!
# Rigidity by equality in the triangle inequality for translated tails
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

variable {p u : ℝ → ℝ} {ν μ σ : Measure ℝ}

/-- The odd part vanishes precisely when the reflected translates agree. -/
def reflectedTransform (σ : Measure ℝ) (u : ℝ → ℝ) (t : ℝ) : ℂ :=
  hat u t - conj (charFun σ t) * hat u t

theorem Variation.translation [IsProbabilityMeasure σ] (hu : Variation ν μ u)
    (he : ∀ t, reflectedTransform σ u (-t) = reflectedTransform σ u t) (x : ℝ) :
    u x - u (-x) = (∫ y, u (y+x) ∂σ) - ∫ y, u (y-x) ∂σ := by
  have hh := back_even he x
  have hi := integrable_char_conj (σ := σ) hu.fourier
  have him (z : ℝ) : back (reflectedTransform σ u) z =
      u z - ∫ y, u (y+z) ∂σ := by
    change back (hat u - (fun t ↦ conj (charFun σ t) * hat u t)) z = _
    rw [back_sub hu.fourier hi, hu.inverse, back_char_conj hu.fourier]
    simp only [hu.inverse, add_comm z]
  rw [him, him, show (∫ y, u (y + -x) ∂σ) = ∫ y, u (y-x) ∂σ by simp [sub_eq_add_neg]] at hh
  linarith

def transfer (σ : Measure ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y, (|u (y+x)| + |u (y-x)|) ∂σ

theorem Variation.transfer_integral [IsProbabilityMeasure σ] (hu : Variation ν μ u) :
    Integrable (transfer σ u) ∧ (∫ x, transfer σ u x) = 2 * ∫ x, |u x| := by
  let G (y x : ℝ) := |u (y+x)| + |u (y-x)|
  have hc := hu.continuous
  have ih (y : ℝ) : Integrable (G y) :=
    (hu.l1.abs.comp_add_left y).add (hu.l1.abs.comp_sub_left y)
  have he (y : ℝ) : (∫ x, G y x) = 2 * ∫ x, |u x| := by
    unfold G
    rw [integral_add (hu.l1.abs.comp_add_left y) (hu.l1.abs.comp_sub_left y),
      integral_add_left_eq_self (fun x ↦ |u x|), integral_sub_left_eq_self (fun x ↦ |u x|),
      two_mul]
  have hi : Integrable (Function.uncurry G) (σ.prod volume) := by
    rw [integrable_prod_iff (by unfold G Function.uncurry; fun_prop)]
    refine ⟨ae_of_all _ ih, (integrable_const (2 * ∫ x, |u x| : ℝ)).congr (ae_of_all _ fun y ↦ ?_)⟩
    rw [← he y]
    exact integral_congr_ae (ae_of_all _ fun x ↦
      (Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))).symm)
  refine ⟨hi.integral_prod_right, ?_⟩
  change (∫ x, ∫ y, G y x ∂σ) = _
  rw [← integral_integral_swap hi]
  simp [he]

private theorem slide [IsFiniteMeasure σ] (hu : Variation ν μ u) (x : ℝ) :
    Integrable (fun y ↦ u (y+x)) σ := by
  have hc := hu.continuous
  exact Integrable.of_bound (by fun_prop) _ (ae_of_all _ fun y ↦ by
    rw [Real.norm_eq_abs]; exact hu.bound _)

/-- Conservation of the total absolute mass makes the inequality an equality
at every point, including the origin. -/
theorem Variation.reflection_equality [IsProbabilityMeasure σ] (hu : Variation ν μ u)
    (he : ∀ t, reflectedTransform σ u (-t) = reflectedTransform σ u t) :
    transfer σ u = fun x ↦ |u x| + |u (-x)| := by
  let C := (∫ t, ‖hat u t‖) / (2*π)
  have hc := hu.continuous
  have ht : Continuous (transfer σ u) := by
    unfold transfer
    refine continuous_of_dominated (bound := fun _ ↦ C+C) (fun _ ↦ by fun_prop)
      (fun x ↦ ae_of_all _ fun y ↦ ?_) (integrable_const _) (ae_of_all _ fun _ ↦ by fun_prop)
    rw [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact add_le_add (hu.bound _) (hu.bound _)
  let f (x : ℝ) := |u x| + |u (-x)|
  have hf : Integrable f := hu.l1.abs.add hu.l1.abs.comp_neg
  have hh (x : ℝ) : f x ≤ transfer σ u x := by
    have ha := slide (σ := σ) hu x
    have hb : Integrable (fun y ↦ u (y-x)) σ := slide hu (-x)
    have h : f x = |u x - u (-x)| := by
      unfold f
      rcases le_total x 0 with hx | hx
      · simp [hu.left x hx]
      · simp [hu.left _ (neg_nonpos.mpr hx)]
    rw [h, hu.translation he x, transfer, integral_add ha.abs hb.abs]
    exact (abs_sub _ _).trans (add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs)
  obtain ⟨hi, hv⟩ := hu.transfer_integral (σ := σ)
  have hz : (∫ x, transfer σ u x - f x) = 0 := by
    rw [integral_sub hi hf, hv]
    unfold f
    rw [integral_add hu.l1.abs hu.l1.abs.comp_neg,
      integral_neg_eq_self (fun x ↦ |u x|) volume, two_mul, sub_self]
  have heq : transfer σ u =ᵐ[volume] f := by
    have h0 := (integral_eq_zero_iff_of_nonneg (f := fun x ↦ transfer σ u x - f x)
      (fun x ↦ sub_nonneg.mpr (hh x)) (hi.sub hf)).mp hz
    exact h0.mono fun _ hx ↦ sub_eq_zero.mp hx
  exact Measure.eq_of_ae_eq heq ht (by fun_prop)

theorem Variation.zero_propagates [IsProbabilityMeasure σ] (hu : Variation ν μ u)
    (he : ∀ t, reflectedTransform σ u (-t) = reflectedTransform σ u t)
    {x : ℝ} (hx : 0 ≤ x) (hz : u x = 0) : ∀ᵐ y ∂σ, u (y+x) = 0 := by
  have hh : transfer σ u x = 0 := by
    rw [hu.reflection_equality he]
    simp [hz, hu.left _ (neg_nonpos.mpr hx)]
  have hi := slide (σ := σ) hu x
  have hj : Integrable (fun y ↦ u (y-x)) σ := slide hu (-x)
  have heq := (integral_eq_zero_iff_of_nonneg
    (f := fun y ↦ |u (y+x)| + |u (y-x)|)
    (fun _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (hi.abs.add hj.abs)).mp hh
  filter_upwards [heq] with y hy
  exact abs_eq_zero.mp (le_antisymm (by
    change |u (y+x)| + |u (y-x)| = 0 at hy
    linarith [abs_nonneg (u (y-x))]) (abs_nonneg _))

/-- The phase test works even without equality of the two means. -/
theorem Variation.rigid [IsFiniteMeasure ν] [IsFiniteMeasure μ] (hu : Variation ν μ u)
    (hp : Window p) (hpos : ∀ᵐ y, y ∈ Ioo (0 : ℝ) 1 → 0 < p y)
    (he : ∀ t, reflectedTransform (law p) u (-t) = reflectedTransform (law p) u t) : ν = μ := by
  have := hp.prob
  have step (x : ℝ) (hx : 0 ≤ x) (hz : u x = 0) :
      ∀ y ∈ Icc (0 : ℝ) 1, u (y+x) = 0 := by
    have hh := hu.zero_propagates he hx hz
    rw [law, ae_withDensity_iff' hp.l1.aemeasurable.ennreal_ofReal] at hh
    have ha : (fun y ↦ u (y+x)) =ᵐ[volume.restrict (Ioo 0 1)] (fun _ ↦ 0) := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hh, hpos] with y hy hp' hy'
      exact hy (ENNReal.ofReal_pos.mpr (hp' hy')).ne'
    have hc := hu.continuous
    have hf : Continuous (fun y ↦ u (y+x)) := by fun_prop
    have hcl := (Measure.eqOn_of_ae_eq ha hf.continuousOn continuousOn_const (by
      rw [isOpen_Ioo.interior_eq]; exact subset_closure)).closure hf continuous_const
    rw [closure_Ioo zero_ne_one] at hcl
    exact fun _ hy ↦ hcl hy
  have hi (n : ℕ) : ∀ x ≤ (n : ℝ), u x = 0 := by
    induction n with
    | zero => simpa using hu.left
    | succ n ih =>
      intro x hx
      rcases le_total x (n : ℝ) with h | h
      · exact ih x h
      · have hk : x - n ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr h, by push_cast at hx; linarith⟩
        simpa using step n (by positivity) (ih _ le_rfl) _ hk
  apply hu.ext
  exact ae_of_all _ fun x ↦ by
    obtain ⟨n,hn⟩ := exists_nat_gt x
    exact hi n x hn.le

end MathPapers.OneSidedSmoothing
