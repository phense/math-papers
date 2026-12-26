module

public import VonKochPrimeError.GapRegularity

/-!
# Finite measurements on a logarithmic grid

Each block uses N left endpoints in [T,2T]. The quadrature bound
has no zero spacing assumption. The phase uses the grid time,
even when the prime sum is evaluated at a rounded index.
-/

@[expose] public section
open Real Set Filter MeasureTheory
open scoped Topology Interval

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

def gridTime (T : ℝ) (N j : ℕ) : ℝ := T + T*((j:ℝ)/N)

def block (f : ℝ → ℂ) (T : ℝ) (N : ℕ) : ℂ :=
  (N:ℝ)⁻¹ • ∑ j ∈ Finset.range N, f (gridTime T N j)

def project (f : ℝ → ℂ) (w T : ℝ) (N : ℕ) : ℂ :=
  block (fun t => f t * phase (-w) t) T N

lemma gridTime_ge {T : ℝ} (hT : 0 ≤ T) (N j : ℕ) : T ≤ gridTime T N j :=
  le_add_of_nonneg_right (by positivity)

lemma block_bound {f g : ℝ → ℂ} {N : ℕ} {T B : ℝ} (hn : 0 < N)
    (h : ∀ j < N, ‖f (gridTime T N j) - g (gridTime T N j)‖ ≤ B) :
    ‖block f T N - block g T N‖ ≤ B := by
  rw [block,block,← smul_sub,← Finset.sum_sub_distrib,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (N:ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ (n := fun _ => B)
    (fun j hj => h j (Finset.mem_range.mp hj))) (by positivity)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

lemma project_bound {f g : ℝ → ℂ} {N : ℕ} {T B : ℝ} (hn : 0 < N) (w : ℝ)
    (h : ∀ j < N, ‖f (gridTime T N j) - g (gridTime T N j)‖ ≤ B) :
    ‖project f w T N - project g w T N‖ ≤ B := by
  refine block_bound hn fun j hj => ?_
  rw [← sub_mul,norm_mul,phase_norm,mul_one]
  exact h j hj

theorem block_integral {f : ℝ → ℂ} {L T : ℝ} {N : ℕ} (ht : 0 ≤ T) (hn : 0 < N)
    (hf : Continuous f) (hl : 0 ≤ L) (h : ∀ s t, ‖f s - f t‖ ≤ L*|s-t|) :
    ‖block f T N - ∫ u in (0:ℝ)..1, f (T+T*u)‖ ≤ L*(T/N) := by
  let a (j : ℕ) := (j:ℝ)/N
  let F (u : ℝ) := f (T+T*u)
  have hc : Continuous F := hf.comp (by fun_prop)
  have hi (j : ℕ) (_ : j < N) : IntervalIntegrable F volume (a j) (a (j+1)) :=
    hc.intervalIntegrable _ _
  have ha (j : ℕ) : a (j+1) - a j = (N:ℝ)⁻¹ := by
    unfold a
    push_cast
    ring
  have he := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [show a 0 = 0 by simp [a],show a N = 1 from div_self (by positivity : (N:ℝ) ≠ 0)] at he
  change ‖block f T N - ∫ u in (0:ℝ)..1, F u‖ ≤ _
  rw [block,Finset.smul_sum,← he,← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ (n := fun _ => L*(T/N)*(N:ℝ)⁻¹) ?_).trans_eq ?_
  · intro j hj
    have hu : a j ≤ a (j+1) := sub_nonneg.mp ((ha j).symm ▸
      (by positivity : 0 ≤ (N:ℝ)⁻¹))
    change ‖(N:ℝ)⁻¹ • F (a j) - ∫ u in a j..a (j+1), F u‖ ≤ _
    rw [← ha j,← intervalIntegral.integral_const,← intervalIntegral.integral_sub
      intervalIntegrable_const (hi j (Finset.mem_range.mp hj)),← abs_of_nonneg (sub_nonneg.mpr hu)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := L*(T/N)) (fun u hx => ?_)).trans_eq ?_
    · rw [uIoc_of_le hu] at hx
      refine (h _ _).trans (mul_le_mul_of_nonneg_left ?_ hl)
      rw [add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg ht,
        abs_of_neg (sub_neg.mpr hx.1),neg_sub,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ((sub_le_sub_right hx.2 _).trans_eq (ha j)) ht
    · simp
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    field_simp


lemma heightBound_nonneg {P : ℝ} (hp : 0 ≤ P) : 0 ≤ heightBound P :=
  mul_nonneg (mul_nonneg (by norm_num) Complex.ramanujanTau_pos.le)
    (sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity)))

theorem project_integral (rh : RiemannHypothesis) {P T : ℝ} {N : ℕ} (hp : 0 ≤ P)
    (ht : 0 ≤ T) (hn : 0 < N) (w : ℝ) :
    ‖project (centered P) w T N - fourier (centered P) w T‖ ≤
      (slopeBound P + heightBound P*|w|) * (T/N) := by
  apply block_integral ht hn _ _ (twisted_lip rh hp w)
  · exact (Continuous.sub (Complex.continuous_ofReal.comp (profile_continuous hp))
      continuous_const).mul (phase_continuous _)
  · exact add_nonneg (slopeBound_pos _).le
      (mul_nonneg (heightBound_nonneg hp) (abs_nonneg _))

theorem project_profile (rh : RiemannHypothesis) {P : ℝ} (hp : 0 ≤ P) (w : ℝ) :
    Tendsto (fun n : ℕ => project (centered P) w n (n^2)) atTop (𝓝 (atom P w)) := by
  have ht := (tendsto_const_nhds (x := slopeBound P + heightBound P*|w|)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd : Tendsto (fun n : ℕ => project (centered P) w n (n^2) -
      fourier (centered P) w n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ht
    filter_upwards [eventually_gt_atTop 0] with n hn
    refine (project_integral rh hp (Nat.cast_nonneg n)
      (by positivity : 0 < n^2) w).trans_eq ?_
    push_cast
    field_simp
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using
    hd.add ((fourier_profile hp w).comp tendsto_natCast_atTop_atTop)

end
end MathPapers.VonKochPrimeError.Single
