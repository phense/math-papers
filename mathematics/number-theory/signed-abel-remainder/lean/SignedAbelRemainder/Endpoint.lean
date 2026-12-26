module

public import SignedAbelRemainder.Drift

/-! # Exact pole recurrence and the first oscillatory endpoint -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

lemma speed_half (j : ℕ) (u : ℝ) : speed j*u/2 = speed (2*j)*u := by
  unfold speed
  push_cast
  ring

lemma B_scaled (rh : RiemannHypothesis) (k j : ℕ) (r u : ℝ) :
    B k (speed j*u) * wt r u = scale (speed (2*j)) r u * A k (speed j*u) := by
  rw [B_eq rh, speed_half, scale]
  ring

lemma scaled_wave_bound (rh : RiemannHypothesis) (k j : ℕ) (r : ℝ) :
    (fun u ↦ scale (speed (2*j)) r u * A k (speed j*u)) =O[atTop]
      scale (speed (2*j)) r := by
  apply IsBigO.of_bound Complex.ramanujanTau
  filter_upwards with u
  rw [norm_mul, mul_comm,Real.norm_eq_abs (A _ _)]
  exact mul_le_mul_of_nonneg_right (A_bound rh k _) (norm_nonneg _)

lemma integrated_B (rh : RiemannHypothesis) (k : ℕ) {j : ℕ} (hj : 0 < j) (r : ℝ) :
    weighted r (fun v ↦ B k (speed j*v)) =O[atTop] scale (speed (2*j)) r := by
  have hc : Continuous (fun t ↦ B k (speed j*t)) := (B_cont rh k).comp (by fun_prop)
  have hl : Local (fun t ↦ B k (speed j*t)) := fun _ _ ↦ hc.intervalIntegrable _ _
  refine prim_bound (speed_pos (by omega)) (hl.mul_wt r) ?_
  simp_rw [B_scaled rh]
  exact scaled_wave_bound rh k j r

lemma I_bound {j : ℕ} (hj : 0 < j) (r : ℝ) :
    I r j =O[atTop] scale (speed j) r :=
  prim_bound (speed_pos hj) (scale_local _ _) (isBigO_refl _ _)

lemma I_parts {j : ℕ} (hj : 0 < j) (r : ℝ) {u : ℝ} (hu : b ≤ u) :
    I r j u = j * (scale (speed j) r u - scale (speed j) r b + r * I (r+1) j u) := by
  let f := fun v ↦ exp (speed j*v)
  have hc : Continuous f := by unfold f; fun_prop
  have h : action r (fun v ↦ (j:ℝ) * f v) u = weighted r f u := by
    refine action_deriv hu (continuous_const.mul hc).continuousOn ?_
      (fun _ _ ↦ hc.intervalIntegrable _ _) _
    intro v _
    have hj' : (j:ℝ) ≠ 0 := by positivity
    apply HasDerivAt.hasDerivWithinAt
    refine ((((hasDerivAt_id' v).const_mul (speed j)).exp).const_mul _).congr_deriv ?_
    unfold f speed
    field_simp
  rw [action_const_mul] at h
  exact h.symm

theorem I_endpoint {j : ℕ} (hj : 0 < j) (r : ℝ) :
    (fun u ↦ I r j u - j * scale (speed j) r u) =O[atTop] scale (speed j) (r+1) := by
  refine (((const_scale (speed_pos hj) (r+1) (-scale (speed j) r b)).add
    ((I_bound hj (r+1)).const_mul_left r)).const_mul_left (j:ℝ)).congr' ?_ .rfl
  filter_upwards [eventually_ge_atTop b] with u hu
  rw [I_parts hj r hu]
  ring

theorem Z_endpoint (rh : RiemannHypothesis) {j : ℕ} (hj : 0 < j) (r : ℝ) :
    (fun u ↦ Z r j u - j * (scale (speed (2*j)) r u * A 0 (speed j*u)))
      =O[atTop] scale (speed (2*j)) (r+1) := by
  refine (((const_scale (speed_pos (show 0 < 2*j by omega)) (r+1)
    (-(B 0 (speed j*b)*wt r b))).add ((integrated_B rh 0 hj (r+1)).const_mul_left r)
      ).const_mul_left (j:ℝ)).congr' ?_ .rfl
  filter_upwards with u
  rw [Z,action,B_scaled rh 0 j r u]
  ring

lemma Z_bound (rh : RiemannHypothesis) {j : ℕ} (hj : 0 < j) (r : ℝ) :
    Z r j =O[atTop] scale (speed (2*j)) r := by
  have he := (Z_endpoint rh hj r).trans (scale_step _ _).isBigO
  simpa only [sub_add_cancel] using he.add ((scaled_wave_bound rh 0 j r).const_mul_left (j:ℝ))

end
end MathPapers.SignedAbel
