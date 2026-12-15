module

public import OneSidedSmoothing.Quotient

/-!
# A one-sided cancellation identity by iteration of translates
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

variable {p v : ℝ → ℝ}

/-- Division by 1-P preserves vanishing of the inverse on the closed left
half-line whenever the quotient is integrable. This uses no boundary values
of analytic functions and requires no convolution inverse. -/
theorem Best.cancel (hp : Best p) {F : ℝ → ℂ} (hF : Integrable F)
    (hz : ∀ x ≤ 0, back (fun t ↦ (1-hat p t)*F t) x = 0)
    {x : ℝ} (hx : x ≤ 0) : back F x = 0 := by
  have := hp.1.prob
  let G (n : ℕ) (t : ℝ) := hat p t ^ n * F t
  have hi (n : ℕ) : Integrable (G n) := by
    refine hF.bdd_mul ((continuous_hat hp.1.l1).pow n).aestronglyMeasurable
      (c := 1) (ae_of_all _ fun t ↦ ?_)
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hp.1.hat_le t)
  have he (n : ℕ) (z : ℝ) : back (G (n+1)) z = ∫ y, back (G n) (z-y) ∂law p := by
    simpa only [one_mul, hp.1.char, G, pow_succ', mul_assoc] using
      back_char_mul (σ := law p) (hi n) 1 z
  have h₀ : G 0 = F := by ext t; simp [G]
  have h₁ (z : ℝ) (hz' : z ≤ 0) : back F z = back (G 1) z := by
    have hh := hz z hz'
    rw [show (fun t ↦ (1-hat p t)*F t) = F-G 1 by
      ext t; simp [G,sub_mul], back_sub hF (hi 1), sub_eq_zero] at hh
    exact hh
  have h (n : ℕ) (z : ℝ) (hz' : z ≤ 0) : back (G n) z = back F z := by
    induction n generalizing z with
    | zero => rw [h₀]
    | succ n ih =>
      rw [he n, h₁ z hz', show (1 : ℕ) = 0+1 by rfl, he 0, h₀]
      exact integral_congr_ae (hp.1.support.mono fun y hy ↦
        ih _ (sub_nonpos.mpr (hz'.trans hy.1.le)))
  have ht : Tendsto (fun n ↦ ∫ t, ‖G n t‖) atTop (𝓝 (∫ _t : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖F t‖)
      (fun n ↦ (hi n).norm.aestronglyMeasurable) hF.norm ?_ ?_
    · intro n
      refine ae_of_all _ fun t ↦ ?_
      unfold G
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (hp.1.hat_le t))
    · filter_upwards [ae_ne_zero] with t ht
      simpa only [G, zero_mul, norm_zero] using
        ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hp.hat_strict ht)).mul_const (F t)).norm
  rw [integral_zero] at ht
  have hh := ge_of_tendsto (ht.div_const (2*π)) (Eventually.of_forall fun n ↦
    show |back F x| ≤ (∫ t, ‖G n t‖) / (2*π) from (h n x hx) ▸ back_bound (G n) x)
  rw [zero_div] at hh
  exact abs_nonpos_iff.mp hh

theorem Tangent.square_left (hv : Tangent v) {x : ℝ} (hx : x ≤ 0) :
    back (fun t ↦ hat v t ^ 2) x = 0 := by
  unfold back
  simp only [sq, hv.hat_convolution hv.toBoth]
  have he : (∫ y, v y * v (x-y)) = 0 := by
    refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
    change v y * v (x-y) = 0
    by_cases hy : y ∈ Ioo (0 : ℝ) 1
    · rw [hv.off (x-y) (fun h ↦ (sub_nonpos.mpr (hx.trans hy.1.le)).not_gt h.1), mul_zero]
    · rw [hv.off y hy, zero_mul]
  rw [he]; simp

theorem Best.ratio_mul (hp : Best p) (hv : Tangent v) (t : ℝ) :
    (1-hat p t) * ratio p v t = hat v t := by
  by_cases ht : t = 0
  · simp [ht,ratio,hat_zero,hv.zero]
  rw [ratio, mul_div_cancel₀ _ (sub_ne_zero.mpr (hp.1.hat_ne_one ht).symm)]

theorem Best.ratio_cancel (hp : Best p) (hv : Tangent v) :
    (∫ t, (hat v t * ratio p v t).re) = 0 := by
  have hi : Integrable (fun t ↦ hat v t * ratio p v t) :=
    hv.hat_two.integrable_mul (hp.ratio_sq hv).1
  have hz (x : ℝ) (hx : x ≤ 0) :
      back (fun t ↦ (1-hat p t)*(hat v t * ratio p v t)) x = 0 := by
    simpa only [mul_left_comm (1-hat p _) (hat v _) _, hp.ratio_mul hv, sq] using
      hv.square_left hx
  rw [← back_zero hi, hp.cancel hi hz le_rfl, mul_zero]

end MathPapers.OneSidedSmoothing
