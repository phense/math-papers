module

public import OneSidedSmoothing.ProbeTail

/-!
# The Fourier transform of every optimal window decays at least linearly
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Regularity

variable {p : ℝ → ℝ} {M A T : ℝ}

theorem absorb (hp : Best p) (hA : 2 ≤ A) (ha : (∫ s, outside p A s) ≤ 1/128)
    (hT : 0 ≤ T) (hM : 0 ≤ M) (h : ∀ s, envelope p T s ≤ M) (t : ℝ) :
    π*envelope p T t ≤ 4*π*|level p| + 2*A*(∫ s, ‖errorTerm p s‖) + (1+π)/2*M := by
  obtain ⟨z,hz,hc⟩ := frequency_contact hp t (le_min hT (abs_nonneg t)) (min_le_right _ _)
  have hi : Integrable (fun s ↦ min T |t| * ‖errorTerm p s‖*‖hat (probe z t) s‖) :=
    (hp.1.error_integrable.norm.const_mul _).mul_bdd
      (continuous_hat (probe_both hz t).l1).norm.aestronglyMeasurable
      (ae_of_all _ fun s ↦ by rw [norm_norm]; exact probe_unit hz t s)
  have h₁ := hp.1.error_integrable.norm.const_mul (2*A)
  have h₂ := (outside_int hp.1 A).const_mul 64
  have h₃ := (probe_both hz t).hat_two.norm.integrable_sq.const_mul (1/4:ℝ)
  have hh := integral_mono hi (h₁.add ((h₂.add h₃).const_mul M))
    (tail_estimate hz hA hT hM h t)
  simp only [Pi.add_apply] at hh
  have hb : (∫ s, 2*A*‖errorTerm p s‖ +
      M*(64*outside p A s + 1/4*‖hat (probe z t) s‖^2)) =
      2*A*(∫ s, ‖errorTerm p s‖) +
        M*(64*(∫ s, outside p A s) + 1/4*(∫ s, ‖hat (probe z t) s‖^2)) := by
    have h₄ : Integrable (fun s ↦ M*(64*outside p A s + 1/4*‖hat (probe z t) s‖^2)) :=
      (h₂.add h₃).const_mul M
    rw [integral_add h₁ h₄,integral_const_mul,integral_const_mul,integral_add h₂ h₃,
      integral_const_mul,integral_const_mul]
  rw [hb] at hh
  unfold envelope
  linarith only [hc,hh,mul_le_mul_of_nonneg_left ha hM,
    mul_le_mul_of_nonneg_left (probe_second hz t) hM]

theorem envelope_limit (hp : Best p) (hA : 2 ≤ A) (ha : (∫ s, outside p A s) ≤ 1/128)
    (hT : 0 ≤ T) (t : ℝ) :
    envelope p T t ≤ 4*π*|level p| + 2*A*(∫ s, ‖errorTerm p s‖) := by
  have hb : BddAbove (range (envelope p T)) := by
    refine ⟨T,?_⟩
    rintro _ ⟨x,rfl⟩
    exact (mul_le_of_le_one_right (le_min hT (abs_nonneg _)) (hp.1.hat_le x)).trans
      (min_le_left _ _)
  let M := sSup (range (envelope p T))
  have hm (x : ℝ) : envelope p T x ≤ M := le_csSup hb (mem_range_self x)
  have hn : 0 ≤ M := (mul_nonneg (le_min hT (abs_nonneg t)) (norm_nonneg _)).trans (hm t)
  let C := 4*π*|level p| + 2*A*(∫ s, ‖errorTerm p s‖)
  have hh : M ≤ (C+(1+π)/2*M)/π := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨x,rfl⟩
    rw [le_div_iff₀' pi_pos]
    exact absorb hp hA ha hT hn hm x
  rw [le_div_iff₀' pi_pos] at hh
  exact (hm t).trans (show M ≤ C by linarith only [hh,mul_le_mul_of_nonneg_right pi_gt_three.le hn])

/-- No differentiability or numerical hypothesis on the window is needed. -/
theorem fourier_decay (hp : Best p) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| * ‖hat p t‖ ≤ C := by
  obtain ⟨A,hA,h⟩ := tail_level hp.1
  have h₀ : 0 ≤ A := by linarith
  refine ⟨4*π*|level p| + 2*A*(∫ s, ‖errorTerm p s‖),by positivity,fun t ↦ ?_⟩
  simpa only [envelope,min_self] using envelope_limit hp hA h (abs_nonneg t) t

end Regularity

end MathPapers.OneSidedSmoothing
