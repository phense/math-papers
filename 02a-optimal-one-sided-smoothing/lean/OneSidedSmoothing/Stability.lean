module

public import OneSidedSmoothing.Cutoff
public import OneSidedSmoothing.Level

/-!
# Quadratic stability on the half-line
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

variable {p u v r : ℝ → ℝ} {ν μ : Measure ℝ}

/-- The L¹ distance of the tails, equal to the one-dimensional
Wasserstein distance for half-line laws of finite mean. -/
def tailDistance (ν μ : Measure ℝ) := ∫ x, |surv ν x - surv μ x|

def tailSquare (ν μ : Measure ℝ) := squareMass (surv ν - surv μ)

theorem split_square (hu : Both u) (hv : Both v) (hr : Both r) (he : v = u-r) :
    squareMass u ≤ 2*squareMass v + 2*squareMass r := by
  have hh := integral_mono hu.l2.integrable_sq
    ((hv.l2.integrable_sq.const_mul 2).add (hr.l2.integrable_sq.const_mul 2))
    (fun x ↦ show u x^2 ≤ 2*v x^2 + 2*r x^2 by
      rw [he,Pi.sub_apply]; nlinarith [sq_nonneg (u x-2*r x)])
  simp only [Pi.add_apply, integral_add (hv.l2.integrable_sq.const_mul _)
    (hr.l2.integrable_sq.const_mul _), integral_const_mul] at hh
  exact hh

theorem split_abs (hu : Both u) (hv : Both v) (hr : Both r) (he : v = u-r) :
    (∫ x, |u x|)^2 ≤ 2*(∫ x, |v x|)^2 + 2*(∫ x, |r x|)^2 := by
  have hh := integral_mono hu.l1.abs (hv.l1.abs.add hr.l1.abs)
    (fun x ↦ show |u x| ≤ |v x| + |r x| by
      simpa only [he,Pi.sub_apply,sub_add_cancel] using abs_add_le (v x) (r x))
  simp only [Pi.add_apply, integral_add hv.l1.abs hr.l1.abs] at hh
  have hl := pow_le_pow_left₀ (integral_nonneg (fun _ ↦ abs_nonneg _)) hh 2
  linarith [sq_nonneg ((∫ x, |v x|)-(∫ x, |r x|))]

theorem Best.stability_base (h : Best p)
    (hn : LawAt ν (first (smooth p))) (fn : FiniteCost ν) :
    tailDistance ν (law (smooth p)) ^ 2 + tailSquare ν (law (smooth p)) ≤
      50000000000 * (J ν - J (law (smooth p))) := by
  obtain ⟨u,hu⟩ := variation_exists hn h.1.smooth_window.at_first fn h.1.smooth_window.finite
  have hv := hu.truncate h.1 hn
  have hr := hu.removed_both
  have hv' := h.truncated_upper hu hn fn hr hv rfl
  have hh := split_square hu.both hv.toBoth hr rfl
  have hl := split_abs hu.both hv.toBoth hr rfl
  obtain ⟨h1,h2⟩ := hu.removed_estimates h.1 hn
  have ht := h.exterior_gap hu hn fn
  obtain ⟨ht0,ht1⟩ := hu.outside_bounds h.1 hn
  have ha := pow_le_pow_left₀ (integral_nonneg (fun _ ↦ abs_nonneg _)) h1 2
  have he : tailDistance ν (law (smooth p)) = ∫ x, |u x| :=
    integral_congr_ae (hu.rep.symm.mono fun _ hx ↦ congrArg abs hx)
  have he' : tailSquare ν (law (smooth p)) = squareMass u :=
    integral_congr_ae (hu.rep.symm.mono fun _ hx ↦ congrArg (· ^ 2) hx)
  rw [he,he']
  linarith [hv.mass_le, mul_le_of_le_one_left ht0 ht1, h.optimal hn fn]

theorem surv_dilate {s : ℝ} (hs : 0 < s) (ν : Measure ℝ) (x : ℝ) :
    surv (dilate s ν) x = surv ν (s⁻¹*x) := by
  by_cases hx : 0 < x
  · rw [surv, indicator_of_mem (mem_Ioi.mpr hx), surv,
      indicator_of_mem (mem_Ioi.mpr (mul_pos (inv_pos.mpr hs) hx)),
      Measure.real, dilate, Measure.map_apply (by fun_prop) measurableSet_Ioi, Measure.real]
    congr 2
    ext y
    simpa only [mem_preimage,mem_Ioi] using (inv_mul_lt_iff₀ hs).symm
  · rw [surv_nonpos _ (not_lt.mp hx), surv_nonpos _
      (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hs).le (not_lt.mp hx))]

theorem tail_dilate {s : ℝ} (hs : 0 < s) (ν μ : Measure ℝ) :
    tailDistance (dilate s ν) (dilate s μ) = s * tailDistance ν μ ∧
    tailSquare (dilate s ν) (dilate s μ) = s * tailSquare ν μ := by
  have ha := Measure.integral_comp_mul_left (fun x ↦ |surv ν x - surv μ x|) s⁻¹
  have hb := Measure.integral_comp_mul_left (fun x ↦ (surv ν x - surv μ x)^2) s⁻¹
  simp only [inv_inv, abs_of_pos hs, smul_eq_mul] at ha hb
  simp only [tailDistance,tailSquare,squareMass,Pi.sub_apply,surv_dilate hs]
  exact ⟨ha,hb⟩

/-- The constants are uniform in the prescribed mean. No density,
support cutoff or higher moment is imposed on the competitor. -/
theorem Best.stability (h : Best p) {a : ℝ} (ha : 0 < a) (hn : LawAt ν a) (fn : FiniteCost ν) :
    (tailDistance ν (optimizer p a) / a)^2 + tailSquare ν (optimizer p a) / a ≤
      3200000000000 * (J ν - (optimalValue p - log a)) := by
  let m := first (smooth p)
  have hm : 0 < m := h.1.smooth_window.first_pos
  have hs := div_pos hm ha
  obtain ⟨hi,he⟩ := finiteCost_dilate_and_value hs fn
  have hu := hn.dilate hs
  rw [div_mul_cancel₀ _ ha.ne'] at hu
  have hh := h.stability_base hu hi
  have hw : dilate (m/a) (optimizer p a) = law (smooth p) := by
    rw [optimizer, ← inv_div]
    exact dilate_inverse (div_pos ha hm) _
  obtain ⟨hd,hq⟩ := tail_dilate hs ν (optimizer p a)
  rw [hw] at hd hq
  rw [hd,hq,he,log_div hm.ne' ha.ne'] at hh
  have hl : 1/8 ≤ m := h.mean_lower
  have hd' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl 2)
    (sq_nonneg (tailDistance ν (optimizer p a) / a))
  have hq' := mul_le_mul_of_nonneg_right (show 1/64 ≤ m from by linarith)
    (show 0 ≤ tailSquare ν (optimizer p a) / a from div_nonneg (squareMass_nonneg _) ha.le)
  rw [div_mul_eq_mul_div, mul_div_assoc, mul_pow,
    div_mul_eq_mul_div, mul_div_assoc m (tailSquare _ _)] at hh
  unfold optimalValue
  change _ ≤ 3200000000000 * (J ν - (J (law (smooth p)) + log m - log a))
  linarith

end MathPapers.OneSidedSmoothing
