module

public import VonKochPrimeError.Moments
public import VonKochPrimeError.AbelWindow

/-!
# An integrated discrepancy for primes

The first moment on each interval, summed with a geometric weight,
pays for the whole variation of a Lipschitz prime test. A pointwise
bound at this step would introduce powers of the logarithm.
-/

@[expose] public section
open Real Set Filter MeasureTheory Chebyshev
open scoped Topology

namespace MathPapers.VonKochPrimeError.Spectrum
noncomputable section

lemma density_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable primeDensityError volume a b := by
  have hn : ∀ t ∈ uIcc a b, t^2 ≠ 0 := by
    rw [uIcc_of_le hab]
    exact fun _ ht => (sq_pos_of_pos (ha.trans_le ht.1)).ne'
  unfold primeDensityError
  simp only [div_eq_mul_inv]
  exact (theta_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable ..)).abs
    |>.mul_continuousOn ((continuousOn_id.pow 2).inv₀ hn)

theorem density_block (rh : RiemannHypothesis) :
    ∃ B : ℝ, 0 < B ∧ ∀ X : ℝ, 2 ≤ X → ∫ t in X..2*X, primeDensityError t ≤ B / √X := by
  obtain ⟨C,hC,h⟩ := joint_moments rh
  refine ⟨2*(2*C/(2*π)),by positivity,fun X hx => ?_⟩
  have hp : 0 < X := by linarith
  have hu : X ≤ 2*X := by linarith
  obtain ⟨hi,he⟩ := h X hx 1 (by norm_num)
  norm_num [Nat.factorial] at hi he
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hu] at he
  have hi' := (intervalIntegrable_iff_integrableOn_Icc_of_le hu).mpr hi
  have hs := sqrt_pos_of_pos hp
  calc
    _ ≤ ∫ t in X..2*X, (2*√X / X^2) * jointError t := by
      refine intervalIntegral.integral_mono_on hu (density_integrable hp hu)
        (hi'.const_mul _) ?_
      intro t ht
      have h₁ := (component_bounds (hx.trans ht.1) (show |(0:ℝ)| ≤ 2 by norm_num)).2.1
      have h₂ : √t ≤ 2*√X := (sqrt_le_left (by positivity)).mpr
        (by nlinarith [ht.2,sq_sqrt hp.le])
      rw [primeDensityError,div_mul_eq_mul_div]
      exact div_le_div₀ (mul_nonneg (by positivity) (joint_nonneg _))
        (h₁.trans (mul_le_mul_of_nonneg_right h₂ (joint_nonneg _))) (by positivity)
        (pow_le_pow_left₀ hp.le ht.1 2)
    _ ≤ (2*√X / X^2) * (C*X*2/(2*π)) := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by
      field_simp
      nlinarith [sq_sqrt hp.le]

theorem density_tail (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      ∫ t in a..b, primeDensityError t ≤ C / √a := by
  obtain ⟨B,hB,h⟩ := density_block rh
  refine ⟨4*B,by positivity,fun a b ha hab => ?_⟩
  have ha₀ : 0 < a := by linarith
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (b/a) (by norm_num : (1:ℝ) < 2)
  have he := ((div_lt_iff₀ ha₀).mp hn).le
  clear hn ha₀
  induction n generalizing a with
  | zero =>
    rw [pow_zero,one_mul] at he
    rw [le_antisymm hab he,intervalIntegral.integral_same]
    positivity
  | succ n ih =>
    have hp : 0 < a := by linarith
    have hu : a ≤ 2*a := by linarith
    have hs := sqrt_pos_of_pos hp
    rcases le_or_gt b (2*a) with hb|hb
    · have hpos : ∀ t, 0 ≤ primeDensityError t :=
        fun t => div_nonneg (abs_nonneg _) (sq_nonneg _)
      refine (intervalIntegral.integral_mono_interval le_rfl hab hb
        (Eventually.of_forall hpos) (density_integrable hp hu)).trans ((h a ha).trans ?_)
      exact div_le_div_of_nonneg_right (by linarith) hs.le
    rw [pow_succ,mul_assoc] at he
    rw [← intervalIntegral.integral_add_adjacent_intervals (density_integrable hp hu)
      (density_integrable (by positivity) hb.le)]
    refine (add_le_add (h a ha) (ih (2*a) (by linarith) hb.le he)).trans ?_
    have hs' : 0 < √(2*a) := by positivity
    have h₁ : 4*√a ≤ 3*√(2*a) := by
      nlinarith [sq_sqrt hp.le,sq_sqrt (show 0 ≤ 2*a by positivity)]
    field_simp
    linarith [mul_le_mul_of_nonneg_left h₁ hB.le]

/-- A signed, compact logarithmic window never costs more than a
constant times the inverse square root of the left endpoint. -/
theorem signed_window (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, 2 ≤ a → a ≤ b →
      ∀ W : ℝ → ℝ, (∀ t, |W t| ≤ 1) → LipschitzWith 1 W →
      (∀ u ≤ log a, W u = 0) → W (log b) = 0 →
      |(∑ p ∈ ⌊b⌋₊.primesLE, log p * (W (log p) / p)) - (∫ s in log a..log b, W s)| ≤
        C / √a := by
  obtain ⟨C,hC,h⟩ := density_tail rh
  refine ⟨8*C,by positivity,fun a b ha hab W hw hl h₀ h₁ => ?_⟩
  have hp : 0 < a := by linarith
  have hi := density_integrable hp hab
  rw [mul_div_assoc]
  exact (window_discrepancy hw hl hp hab h₀ h₁ hi).trans
    (mul_le_mul_of_nonneg_left (h a b ha hab) (by norm_num))

end
end MathPapers.VonKochPrimeError.Spectrum
