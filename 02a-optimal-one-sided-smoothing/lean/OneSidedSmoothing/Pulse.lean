module

public import OneSidedSmoothing.FeasiblePath
public import OneSidedSmoothing.Separation

/-!
# Admissible signed perturbations of the optimal density
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {p v g : ℝ → ℝ} {M b L : ℝ}

structure Pulse (v g : ℝ → ℝ) : Prop extends Tangent g where
  centered : (∫ x, x*g x) = 0
  bounded : ∃ η > 0, ∃ C : ℝ, ∀ x, |g x| ≤ C ∧ (1-η ≤ x → g x = 0)
  decay : ∃ D ≥ 0, ∀ t, 0 < t → t*‖hat g t‖ ≤ D
  relation : ∀ t, hat g t = (t:ℂ)*Complex.I*hat v t

def perturbed (p g : ℝ → ℝ) (L : ℝ) := smooth p + amplify L⁻¹ g

theorem signed_moment (hg : Integrable g) (ho : ∀ x, x ∉ Ioo (0:ℝ) 1 → g x = 0) :
    Integrable (fun x ↦ x*g x) := by
  refine hg.norm.mono' (measurable_id.aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Ioo (0:ℝ) 1
  · rw [norm_mul,Real.norm_eq_abs,abs_of_pos hx.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hx.2.le
  · simp [ho x hx]

theorem Pulse.windows (h : Pulse v g) (hp : Best p) :
    ∀ᶠ L : ℝ in atTop, Window (perturbed p g L) := by
  obtain ⟨η,hη,C,hC⟩ := h.bounded
  have hw := hp.1.smooth_window
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (70*C/η)] with L hL h₀
  refine ⟨⟨hw.l1.add (h.l1.const_mul _),hw.l2.add (h.l2.const_mul _)⟩,?_,?_,?_⟩
  · intro x
    simp only [perturbed,Pi.add_apply,amplify]
    by_cases hx : g x = 0
    · simpa only [hx,mul_zero,add_zero] using hw.nn x
    have hu : x ∈ Ioo (0:ℝ) 1 := by by_contra ht;exact hx (h.off x ht)
    have hl := lt_of_not_ge (mt (hC x).2 hx)
    have hh := LogEnergy.smooth_lower hp hu.1 hu.2
    rw [inv_mul_eq_div,← neg_le_iff_add_nonneg,← neg_div,div_le_iff₀ hL]
    rw [div_le_iff₀ hη] at h₀
    linarith only [h₀,mul_le_mul_of_nonneg_right hh hL.le,
      mul_le_mul_of_nonneg_right hl.le hL.le,(abs_le.mp (hC x).1).1]
  · intro x hx
    simp [perturbed,amplify,hw.off x hx,h.off x hx]
  · simp only [perturbed,Pi.add_apply,amplify,integral_add hw.l1 (h.l1.const_mul _),
      hw.mass,integral_const_mul,h.zero,mul_zero,add_zero]

theorem Pulse.fixed_mean (h : Pulse v g) (hp : Window p) (L : ℝ) :
    first (perturbed p g L) = first (smooth p) := by
  have hi := signed_moment h.l1 h.off
  simp only [perturbed,Pi.add_apply,first,amplify,mul_add,mul_left_comm _ L⁻¹,
    integral_add hp.smooth_window.moment_integrable (hi.const_mul _),integral_const_mul,
    h.centered,mul_zero,add_zero]

theorem Pulse.transform (h : Pulse v g) (hp : Window p) (hq : Window (perturbed p g L))
    (t : ℝ) :
    charFun (law (perturbed p g L)) t =
      charFun (law (smooth p)) t + (L⁻¹:ℝ)*hat g t := by
  rw [hq.char,hp.smooth_window.char,← amplify_hat,hat,hat,hat]
  simp only [perturbed, Pi.add_apply,Complex.ofReal_add,mul_add]
  exact integral_add (integrable_wave_mul hp.smooth_window.l1.ofReal _)
    (integrable_wave_mul (show Integrable (amplify L⁻¹ g) from h.l1.const_mul _).ofReal _)

theorem Pulse.feasible (h : Pulse v g) (hp : Best p) :
    ∃ M, Feasible p v (perturbed p g) M := by
  obtain ⟨D,hD,hg⟩ := h.decay
  refine ⟨280+D,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),h.windows hp] with L hL hq
  have hL' := zero_lt_one.trans_le hL
  refine ⟨hq,h.fixed_mean hp.1 L,?_,?_⟩
  · refine test_of_decay hq.at_first (by linarith) (by linarith [hq.first_le]) fun t ht ↦ ?_
    have he := window_decay hp.1 t ht
    rw [le_div_iff₀ (mul_pos hp.1.first_pos ht)] at he
    have hh := mul_le_mul_of_nonneg_left hp.first_lower
      (mul_nonneg (show 0 ≤ amplitude (law (smooth p)) t from norm_nonneg _) ht.le)
    rw [le_div_iff₀ ht,amplitude,h.transform hp.1 hq]
    refine le_trans (mul_le_mul_of_nonneg_right (norm_add_le _ _) ht.le) ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL')]
    unfold amplitude at he hh
    linarith only [hh,he,hg t ht,mul_le_of_le_one_left (mul_nonneg ht.le
      (norm_nonneg (hat g t))) (inv_le_one_of_one_le₀ hL)]
  · intro t ht
    apply Mode.of_difference hp.1 ht
    rw [h.transform hp.1 hq,add_sub_cancel_left,Complex.ofReal_inv,
      mul_inv_cancel_left₀ (by exact_mod_cast hL'.ne' : (L:ℂ) ≠ 0),h.relation]

end Response

end MathPapers.OneSidedSmoothing
