module

public import OneSidedSmoothing.LogMultiplier

/-!
# Integrated transverse control by the deficit and the original high frequency fee
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {p u : ℝ → ℝ} {ν : Measure ℝ} {l : ℝ}

theorem rebate_large_integral (hp : Best p) (hu : Variation ν (law (smooth p)) u)
    (hn : LawAt ν (first (smooth p))) (fn : FiniteCost ν)
    (hi : IntegrableOn (logRebate ν (law (smooth p)) u) (Ioi 1)) (hl : 0 ≤ l) :
    l * (∫ t in Ioi 1, logRebate ν (law (smooth p)) u t) ≤
      π * tailSquare ν (law (smooth p)) + l^2 * (∫ t in Ioi 1, logPhase p t ^ 2) +
      (J ν - J (law (smooth p))) + 2*l^2*(J ν + first (smooth p)) := by
  have hs : Ioi (1:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  have hs' : Ioi (1:ℝ) ≤ᵐ[volume] Ioi 0 := Eventually.of_forall @hs
  have h₀ : IntegrableOn (fun t ↦ ‖hat u t‖^2) (Ioi 0) :=
    hu.both.hat_two.norm.integrable_sq.integrableOn
  have h₁ := h₀.mono_set hs
  have h₂ := (logPhase_integrable hp).const_mul (l^2)
  have h₃ := (hu.dual hp.1 fn).1
  have h₄ := h₃.mono_set hs
  have h₅ := (IntegrableOn.mono_set fn hs).const_mul (2*l^2)
  have ie : (∫ t in Ioi 1, ‖hat u t‖^2) ≤ π * tailSquare ν (law (smooth p)) := by
    refine (setIntegral_mono_set h₀ (ae_of_all _ fun _ ↦ sq_nonneg _) hs').trans_eq ?_
    rw [hu.both.hat_half]
    exact congrArg (π * ·) (integral_congr_ae (hu.rep.mono fun _ hx ↦ congrArg (· ^ 2) hx))
  have id' : (∫ t in Ioi 1, defect p ν t) ≤ J ν - J (law (smooth p)) :=
    (setIntegral_mono_set h₃ (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact defect_nonneg p ν ht) hs').trans (hp.gap hu hn fn)
  have ix := setIntegral_mono_on (hi.const_mul l) (((h₁.add h₂).add h₄).add h₅)
    measurableSet_Ioi (fun _ ht ↦ rebate_young hu hp.1 ht hl)
  rw [integral_const_mul, integral_add' ((h₁.add h₂).add h₄) h₅, integral_add' (h₁.add h₂) h₄,
    integral_add' h₁ h₂,integral_const_mul,integral_const_mul] at ix
  exact ix.trans (add_le_add (add_le_add (add_le_add ie le_rfl) id')
    (mul_le_mul_of_nonneg_left (upper_tail_fee hn fn) (by positivity)))

theorem smooth_log_integrable (hp : Window p) :
    IntegrableOn (logKernel (law (smooth p))) (Ioi 0) := by
  have h := hp.smooth_window.at_first
  have := h.1
  have hn := mean_nonneg h
  have hd := hp.first_pos
  have hh : Test (amplitude (law (smooth p))) (1 + first (smooth p) + 2/first p) := by
    refine test_of_decay h (by linarith [show 0 < 2/first p by positivity])
      (by linarith [show 0 < 2/first p by positivity]) fun t ht ↦ (window_decay hp t ht).trans ?_
    rw [← div_div]
    exact div_le_div_of_nonneg_right (by linarith) ht.le
  exact hh.log_integrable

end Prime

end MathPapers.OneSidedSmoothing
