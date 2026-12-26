module

public import SignedAbelRemainder.Expansion

/-! # The entire family of normalized residuals -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

/-- Multiplier of the common oscillation. Odd indices carry no wave. -/
def coeff (n : ℕ) : ℝ := if 2 ∣ n then -((n/2:ℕ):ℝ) * mob (n/2) else 0

def model (n : ℕ) (u : ℝ) : ℝ := coeff n * A 0 (speed (n/2)*u)

/-- The subtraction stops *before* n. The deterministic bias is removed afterwards. -/
def R (r c : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  (D r c u - through r (n-1) u) / scale (speed n) r u - n * mob n

lemma coeff_even (j : ℕ) : coeff (2*j) = -(j:ℝ) * mob j := by simp [coeff]

lemma model_even (j : ℕ) (u : ℝ) :
    model (2*j) u = -(j:ℝ) * mob j * A 0 (speed j*u) := by
  rw [model,coeff_even,Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]

lemma T_cont (rh : RiemannHypothesis) (r : ℝ) (n : ℕ) {u : ℝ} (hu : b ≤ u) :
    ContinuousOn (T r n) (Icc b u) := by
  unfold T
  refine (continuousOn_const.mul (prim_cont (scale_local (speed n) r) hu)).sub ?_
  by_cases hn : 2 ∣ n
  · simp only [ite_eq_left hn]
    exact continuousOn_const.mul (Z_cont rh _ _ hu)
  · simp only [ite_eq_right hn]
    exact continuousOn_const

lemma R_cont (rh : RiemannHypothesis) (r c : ℝ) (n : ℕ) {u : ℝ} (hu : b ≤ u) :
    ContinuousOn (R r c n) (Icc b u) := by
  have hc : ContinuousOn (through r (n-1)) (Icc b u) :=
    continuousOn_finsetSum _ (fun j _ ↦ T_cont rh r j hu)
  have hs : ContinuousOn (scale (speed n) r) (Icc b u) :=
    fun v hv ↦ (scale_deriv _ _ (b_pos.trans_le hv.1)).continuousAt.continuousWithinAt
  exact (((D_cont r c hu).sub hc).div hs
    (fun v hv ↦ (scale_pos _ _ (b_pos.trans_le hv.1)).ne')).sub continuousOn_const

lemma through_step {n : ℕ} (hn : 2 ≤ n) (r u : ℝ) :
    through r n u = through r (n-1) u + T r n u := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  exact Finset.sum_Icc_succ_top hn (fun i ↦ T r i u)

theorem term_endpoint (rh : RiemannHypothesis) (r : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (fun u ↦ T r n u - scale (speed n) r u * (n * mob n + model n u))
      =O[atTop] scale (speed n) (r+1) := by
  have h := (I_endpoint (show 0 < n by omega) r).const_mul_left (mob n)
  by_cases hd : 2 ∣ n
  · obtain ⟨j,rfl⟩ := hd
    have hz := (Z_endpoint rh (show 0 < j by omega) r).const_mul_left (mob j)
    refine (h.sub hz).congr' ?_ .rfl
    filter_upwards with u
    rw [model_even,T,ite_eq_left (dvd_mul_right 2 j),
      Nat.mul_div_cancel_left j (by norm_num : 0 < 2)]
    ring
  · refine h.congr' ?_ .rfl
    filter_upwards with u
    rw [model,coeff,T,ite_eq_right hd,ite_eq_right hd]
    ring

lemma normalized_error {a r : ℝ} {f : ℝ → ℝ} (h : f =O[atTop] scale a (r+1)) :
    (fun u ↦ f u / scale a r u) =O[atTop] (fun u : ℝ ↦ u⁻¹) := by
  refine (h.mul (isBigO_refl (fun u ↦ (scale a r u)⁻¹) atTop)).congr'
    (Eventually.of_forall fun _ ↦ (div_eq_mul_inv ..).symm) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  have hp := scale_pos a r hu
  rw [show scale a (r+1) u = scale a r u / u by
    rw [scale,scale,wt,wt,show -(r+1) = -r-1 by ring,rpow_sub_one hu.ne',mul_div_assoc] ]
  field_simp

/-- All fixed weights have the same model, with inverse-logarithmic error. -/
theorem profile_rate (rh : RiemannHypothesis) {r : ℝ} (hr : 0 < r)
    (c : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (fun u ↦ R r c n u - model n u) =O[atTop] (fun u : ℝ ↦ u⁻¹) := by
  have hg := scale_gap (speed_anti (show 0 < n by omega) (Nat.lt_succ_self n)) r (r+1)
  have he := (expansion rh hr c hn).trans hg.isBigO
  refine (normalized_error (he.add (term_endpoint rh r hn))).congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  have hs := scale_pos (speed n) r hu
  rw [through_step hn,R]
  field_simp
  ring

theorem profile_limit (rh : RiemannHypothesis) {r : ℝ} (hr : 0 < r)
    (c : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (fun u ↦ R r c n u - model n u) atTop (𝓝 0) :=
  (profile_rate rh hr c hn).trans_tendsto tendsto_inv_atTop_zero

theorem weight_invariance (rh : RiemannHypothesis) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (c d : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (fun u ↦ R r c n u - R s d n u) =O[atTop] (fun u : ℝ ↦ u⁻¹) := by
  simpa only [sub_sub_sub_cancel_right] using (profile_rate rh hr c hn).sub
    (profile_rate rh hs d hn)

theorem inactive_limit (rh : RiemannHypothesis) {r : ℝ} (hr : 0 < r)
    (c : ℝ) {n : ℕ} (hn : 2 ≤ n) (hz : ¬2 ∣ n ∨ mob (n/2) = 0) :
    Tendsto (R r c n) atTop (𝓝 0) := by
  have hc : coeff n = 0 := by
    unfold coeff
    rcases hz with h | h <;> simp [h]
  simpa only [model,hc,zero_mul,sub_zero] using profile_limit rh hr c hn

end
end MathPapers.SignedAbel
