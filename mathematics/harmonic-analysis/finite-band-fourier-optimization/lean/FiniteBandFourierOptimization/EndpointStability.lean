-- SPDX-License-Identifier: CC-BY-4.0
module

public import FiniteBandFourierOptimization.Sampling

/-!
# Certifying the terminal modulus of a near minimizer

A fixed trial curve has a quadratic upper bound in bandwidth, whereas the
optimum has an affine lower bound. Testing at the vertex bounds the
difference between their slopes in terms of the cost gap.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter

namespace MathPapers.FiniteBandFourierOptimization.Cutoff

open Plane

variable {a T U t : ℝ} {ν μ : Measure ℝ}

theorem scaled_slope (hn : LawAt ν 1) (ht : 0 < t) (T : ℝ) :
    |T * lossFromPoint ν t - (‖charFun ν T‖-1)| ≤ 2*|t-T| := by
  have hh := (abs_norm_sub_norm_le (charFun ν t) 1).trans (hn.chord t)
  rw [norm_one,abs_of_pos ht,mul_one] at hh
  have hl : |lossFromPoint ν t| ≤ 1 := by
    rwa [lossFromPoint,abs_div,abs_of_pos ht,div_le_one ht]
  have hc := amplitude_lipschitz hn t T
  rw [one_mul] at hc
  have he : T*lossFromPoint ν t - (‖charFun ν T‖-1) =
      (T-t)*lossFromPoint ν t + (‖charFun ν t‖-‖charFun ν T‖) := by
    unfold lossFromPoint
    field_simp
    ring
  rw [he,two_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ hc)
  rw [abs_mul,abs_sub_comm T t]
  exact mul_le_of_le_one_right (abs_nonneg _) hl

def trial (ν : Measure ℝ) (U : ℝ) := ∫ t in (0:ℝ)..U, lossFromPoint ν t

theorem trial_quadratic (hn : LawAt ν 1) (ht : 0 < T) (hu : 0 < U) :
    T * trial ν U ≤ T * trial ν T + (‖charFun ν T‖-1)*(U-T) + (U-T)^2 := by
  let F (u : ℝ) := T * trial ν u - (‖charFun ν T‖-1)*(u-T) - (u-T)^2
  let G (u : ℝ) := T * lossFromPoint ν u - (‖charFun ν T‖-1) - 2*(u-T)
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt F (G x) x := by
    have hh := (hasDerivAt_id' x).sub_const T
    convert (((trial_derivative hn hx).const_mul T).sub
      (hh.const_mul (‖charFun ν T‖-1))).sub (hh.pow 2) using 1
    · rfl
    · simp [G]
  have he : F U ≤ F T := by
    rcases lt_trichotomy U T with h|rfl|h
    · obtain ⟨x,hx,hs⟩ := exists_hasDerivAt_eq_slope F G h
        (fun z hz ↦ (hd _ (hu.trans_le hz.1)).continuousAt.continuousWithinAt)
        (fun z hz ↦ hd _ (hu.trans hz.1))
      have hb := (abs_le.mp (scaled_slope hn (hu.trans hx.1) T)).1
      rw [abs_of_neg (sub_neg.mpr hx.2)] at hb
      have hg : 0 ≤ G x := by unfold G; linarith only [hb]
      rw [hs,le_div_iff₀ (sub_pos.mpr h),zero_mul] at hg
      exact sub_nonneg.mp hg
    · exact le_rfl
    obtain ⟨x,hx,hs⟩ := exists_hasDerivAt_eq_slope F G h
      (fun z hz ↦ (hd _ (ht.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz ↦ hd _ (ht.trans hz.1))
    have hb := (abs_le.mp (scaled_slope hn (ht.trans hx.1) T)).2
    rw [abs_of_pos (sub_pos.mpr hx.1)] at hb
    have hg : G x ≤ 0 := by unfold G; linarith only [hb]
    rw [hs,div_le_iff₀ (sub_pos.mpr h),zero_mul] at hg
    exact sub_nonpos.mp hg
  unfold F at he
  linarith only [he]

theorem endpoint_unit (hn : LawAt ν 1) (hm : Solves μ 1 T) (ht : 0 < T) :
    (‖charFun ν T‖-‖charFun μ T‖)^2 ≤ 4*T*(shortCost ν T-shortCost μ T) := by
  have := hn.1
  let U := T - (‖charFun ν T‖-‖charFun μ T‖)/2
  have hu : 0 < U := by
    have hb := (terminal_range ht).2.2
    rw [hm.terminal_eq ht] at hb
    unfold U
    linarith only [ht,hb,norm_charFun_le_one (μ:=ν) T]
  have hl : relativeValue T + (U-T)*((terminal T-1)/T) ≤ trial ν U :=
    (affine_bound ht hu).trans (trial_integral hn hu)
  have hh := (mul_le_mul_of_nonneg_left hl ht.le).trans (trial_quadratic hn ht hu)
  have he : T * ((U-T)*((terminal T-1)/T)) = (U-T)*(terminal T-1) := by field_simp
  rw [mul_add,he,hm.terminal_eq ht,hm.relative,trial,intervalIntegral.integral_of_le ht.le,
    (point_difference hn T).2] at hh
  unfold U at hh
  linarith only [hh]

theorem endpoint_stability (hn : LawAt ν a) (hm : Solves μ a T) (ha : 0 < a) (ht : 0 < T) :
    (‖charFun ν T‖-‖charFun μ T‖)^2 ≤ 4*(a*T)*(shortCost ν T-shortCost μ T) := by
  have hl := hn.dilate (inv_pos.mpr ha)
  rw [inv_mul_cancel₀ ha.ne'] at hl
  have he := endpoint_unit hl (hm.normalize ha) (mul_pos ha ht)
  have hh := scale_difference hn hm.law (inv_pos.mpr ha) T
  rw [div_inv_eq_mul,mul_comm T] at hh
  rwa [hh,dilate,dilate,charFun_map_mul,charFun_map_mul,inv_mul_cancel_left₀ ha.ne'] at he

/-- For a grid of approximate optimizers, the extra error depends only on
upper bounds for the individual primal gaps. -/
theorem approximate_grid {h : ℝ} {n : ℕ} {r e : ℕ → ℝ}
    (ha : 0 < a) (hh : 0 < h) (hn : 0 < n)
    (data : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ ν : Measure ℝ,
      LawAt ν a ∧ r k = ‖charFun ν (k*h)‖ ∧
        ∀ {μ : Measure ℝ}, LawAt μ a → shortCost ν (k*h) ≤ shortCost μ (k*h) + e k) :
    |log (n*h) + observations r n - (fullValue-log a)| ≤
      max (a*h) (2*π/(n*(a*h))) +
        ∑ k ∈ Finset.range n, √(4*(a*(((k+1:ℕ):ℝ)*h))*e (k+1))/((k+1:ℕ):ℝ) := by
  choose μ hμ using fun k : ℕ ↦ exists_solution ha (k*h)
  let s (k : ℕ) := ‖charFun (μ k) (k*h)‖
  have he : GridData s n a h := fun k _ _ ↦ ⟨μ k, hμ k, rfl⟩
  have hb (k : ℕ) (hk : k ∈ Finset.range n) :
      |r (k+1)-s (k+1)| ≤ √(4*(a*(((k+1:ℕ):ℝ)*h))*e (k+1)) := by
    obtain ⟨ν,hν,hr,hc⟩ := data (k+1) (Nat.succ_pos k) (Finset.mem_range.mp hk)
    have ht : 0 < ((k+1:ℕ):ℝ)*h := by positivity
    rw [hr]
    exact abs_le_sqrt ((endpoint_stability hν (hμ _) ha ht).trans
      (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr (hc (hμ _).law)) (by positivity)))
  have heq : log (n*h) + observations r n - (fullValue-log a) =
      log (n*h) + observations s n - (fullValue-log a) + (observations r n-observations s n) := by
    ring
  rw [heq]
  refine (abs_add_le _ _).trans (add_le_add (he.error ha hh hn) ?_)
  unfold observations
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (by positivity : 0 < ((k+1:ℕ):ℝ))]
  exact div_le_div_of_nonneg_right (hb k hk) (by positivity)

end MathPapers.FiniteBandFourierOptimization.Cutoff
