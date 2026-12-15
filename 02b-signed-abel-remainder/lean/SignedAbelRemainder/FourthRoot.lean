module

public import SignedAbelRemainder.Profiles

/-! # The oscillation from the zeros in the square correction -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

lemma mob_two : mob 2 = -1 := by
  unfold mob; rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two]; norm_num

lemma mob_three : mob 3 = -1 := by
  unfold mob; rw [ArithmeticFunction.moebius_apply_prime Nat.prime_three]; norm_num

lemma mob_four : mob 4 = 0 := by
  have he := ArithmeticFunction.moebius_apply_prime_pow Nat.prime_two (show 2 ≠ (0:ℕ) by decide)
  norm_num at he
  unfold mob
  exact_mod_cast he

lemma coeff_two : coeff 2 = -1 := by norm_num [coeff,mob]

lemma coeff_four : coeff 4 = 2 := by norm_num [coeff,mob_two]

lemma square_model (u : ℝ) : model 2 u = -A 0 u := by
  norm_num [model,coeff_two,speed]

lemma fourth_model (u : ℝ) : model 4 u = 2 * A 0 (u/2) := by
  rw [model,coeff_four]
  norm_num [speed]
  ring_nf

theorem first_terms (r u : ℝ) :
    T r 2 u = -I r 2 u - Z r 1 u ∧ T r 3 u = -I r 3 u ∧ T r 4 u = Z r 2 u := by
  have hm : mob 1 = 1 := by simp [mob]
  norm_num [T,mob_two,mob_three,mob_four,hm]

lemma through_three (r u : ℝ) :
    through r 3 u = -I r 2 u - Z r 1 u - I r 3 u := by
  have h2 : through r 2 u = T r 2 u := by simp [through]
  obtain ⟨hs,hc,_⟩ := first_terms r u
  rw [through_step (show 2 ≤ 3 by decide)]
  change through r 2 u + T r 3 u = _
  rw [h2,hs,hc]
  ring

lemma fourth_residual (r c : ℝ) {u : ℝ} (hu : 0 < u) :
    R r c 4 u = u^r / exp (u/4) * (D r c u + I r 2 u + I r 3 u + Z r 1 u) := by
  rw [R,show (4:ℕ)-1 = 3 by decide,through_three,mob_four,scale,wt,rpow_neg hu.le]
  have hs : speed 4 * u = u/4 := by norm_num [speed]; ring
  rw [hs]
  have hp := rpow_pos_of_pos hu r
  field_simp
  ring

/-- Full lower-scale integrals, for every fixed positive real logarithmic weight. -/
theorem fourth_weighted (rh : RiemannHypothesis) {r : ℝ} (hr : 0 < r) (c : ℝ) :
    (fun u ↦ u^r / exp (u/4) * (D r c u + I r 2 u + I r 3 u + Z r 1 u) -
      2 * A 0 (u/2)) =O[atTop] (fun u : ℝ ↦ u⁻¹) := by
  refine (profile_rate rh hr c (show 2 ≤ 4 by decide)).congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  rw [fourth_residual _ _ hu,fourth_model]

/-- The original prime-counting error, with Li based at 2. -/
theorem fourth_root (rh : RiemannHypothesis) :
    Tendsto (fun x : ℝ ↦ (log x)^2 / x^((1:ℝ)/4) *
      (VonKochPrimeError.defect x + I 2 2 (log x) + I 2 3 (log x) + Z 2 1 (log x)) -
      2 * A 0 (log x/2)) atTop (𝓝 0) := by
  have h := (fourth_weighted rh (by norm_num : (0:ℝ) < 2) (2/b)).trans_tendsto
    tendsto_inv_atTop_zero
  refine (h.comp tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  have hp : 0 < x := by linarith
  have hb : b ≤ log x := log_le_log (by norm_num) hx
  simp only [Function.comp_apply,D_two hb,exp_log hp,rpow_two,rpow_def_of_pos hp,
    mul_one_div]

end
end MathPapers.SignedAbel
