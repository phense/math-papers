module

public import OneSidedSmoothing.Rigidity

/-!
# Equality in the dual bound forces equality of the laws
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

variable {p u : ℝ → ℝ} {ν : Measure ℝ}

theorem reflected_neg (σ : Measure ℝ) (u : ℝ → ℝ) (t : ℝ) :
    reflectedTransform σ u (-t) = conj (reflectedTransform σ u t) := by
  simp only [reflectedTransform, hat_neg, charFun_neg, map_sub, map_mul]

theorem Variation.even_of_defect (hu : Variation ν (law (smooth p)) u) (hp : Window p)
    (hz : defect p ν =ᵐ[volume.restrict (Ioi 0)] 0) :
    ∀ t, reflectedTransform (law p) u (-t) = reflectedTransform (law p) u t := by
  have := hp.prob
  have hc : Continuous (reflectedTransform (law p) u) := by
    have hh := continuous_hat hu.l1
    unfold reflectedTransform
    fun_prop
  have he : (fun t ↦ reflectedTransform (law p) u (-t)) =ᵐ[volume.restrict (Ioi 0)]
      reflectedTransform (law p) u := by
    filter_upwards [hz, ae_restrict_mem measurableSet_Ioi] with t ht ht'
    have hpos : 0 < t := ht'
    have hh : ‖paired p ν t‖ = (paired p ν t).re := by
      rw [norm_paired]
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp ht).resolve_right hpos.ne')
    have hi : (paired p ν t).im = 0 := by
      have h := Complex.sq_norm_sub_sq_re (paired p ν t)
      rw [hh, sub_self] at h
      exact sq_eq_zero_iff.mp h.symm
    rw [hu.paired_eq hp hpos, Complex.add_im, Complex.ofReal_im, zero_add,
      Complex.im_ofReal_mul] at hi
    have him := (mul_eq_zero.mp hi).resolve_left hpos.ne'
    have ha : reflectedTransform (law p) u t =
        (‖1-hat p t‖ : ℂ) * (conj (phase (hat p t)) * hat u t) := by
      rw [reflectedTransform, hp.char, ← one_sub_mul, ← map_one (conj : ℂ →+* ℂ),
        ← map_sub, phase_mul (hat p t), map_mul, Complex.conj_ofReal, mul_assoc, map_one]
    rw [reflected_neg, Complex.conj_eq_iff_im, ha, Complex.im_ofReal_mul, him, mul_zero]
  have hs : EqOn (fun t ↦ reflectedTransform (law p) u (-t))
      (reflectedTransform (law p) u) (Ioi (0 : ℝ)) :=
    Measure.eqOn_of_ae_eq he (hc.comp continuous_neg).continuousOn hc.continuousOn (by
      rw [isOpen_Ioi.interior_eq]; exact subset_closure)
  intro t
  rcases lt_trichotomy t 0 with h | h | h
  · simpa only [neg_neg] using (hs (show -t ∈ Ioi (0 : ℝ) from neg_pos.mpr h)).symm
  · simp [h]
  · exact hs h

theorem Best.equality (h : Best p) (hn : LawAt ν (first (smooth p))) (fn : FiniteCost ν)
    (he : J ν = J (law (smooth p))) : ν = law (smooth p) := by
  have := hn.1
  have := h.1.smooth_window.prob
  obtain ⟨u,hu⟩ := variation_exists hn h.1.smooth_window.at_first fn h.1.smooth_window.finite
  have hl := h.gap hu hn fn
  rw [he, sub_self] at hl
  have hh : 0 ≤ᵐ[volume.restrict (Ioi 0)] defect p ν :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ defect_nonneg p ν ht
  have hz := (integral_eq_zero_iff_of_nonneg_ae hh (hu.dual h.1 fn).1).mp
    (le_antisymm hl (integral_nonneg_of_ae hh))
  exact hu.rigid h.1 (h.positive.mono fun x hx hx' ↦
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/70) (hx hx')) (hu.even_of_defect h.1 hz)

end MathPapers.OneSidedSmoothing
