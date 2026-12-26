module

public import OneSidedSmoothing.ShapePrice

/-!
# Uniform conversion from the shape parameter to the large logarithm
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {p : ℝ → ℝ} {a b ε u : ℝ}

theorem strength_limit (p : ℝ → ℝ) (a : ℝ) :
    Tendsto (fun u ↦ strength p u a) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [Z_limit.eventually
    (eventually_ge_atTop (b+log a-log (first (smooth p))))] with u hu
  unfold strength
  linarith

theorem strength_relative (p : ℝ → ℝ) (a b : ℝ) :
    Tendsto (fun u ↦ 2*u*b/strength p u a) atTop (𝓝 (4*b)) := by
  have ht := ((relative_Z.sub ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (log a))).add
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (log (first (smooth p)))))
  rw [mul_zero,mul_zero,sub_zero,add_zero] at ht
  have he := (tendsto_const_nhds (x := 2*b)).div ht (by norm_num)
  rw [show 2*b/(1/2) = 4*b by ring] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  simp only [Pi.div_apply,← div_eq_mul_inv,← sub_div,← add_div,div_div_eq_mul_div]
  unfold strength
  ring

theorem strength_endpoints (p : ℝ → ℝ) (a b : ℝ) (hε : 0 < ε) :
    ∀ᶠ u in atTop, (4*b-ε)*strength p u a ≤ 2*u*b ∧
      2*u*b ≤ (4*b+ε)*strength p u a := by
  filter_upwards [(strength_limit p a).eventually (eventually_gt_atTop (0:ℝ)),
    (strength_relative p a b).eventually (lt_mem_nhds (by linarith : 4*b-ε < 4*b)),
    (strength_relative p a b).eventually (gt_mem_nhds (by linarith : 4*b < 4*b+ε))]
    with u hu hl hh
  exact ⟨((lt_div_iff₀ hu).mp hl).le,((div_lt_iff₀ hu).mp hh).le⟩

theorem strength_uniform {P : ℝ → Prop} (p : ℝ → ℝ) (b : ℝ)
    (hε : 0 < ε) (hP : ∀ᶠ L in atTop, P L) :
    ∀ᶠ u in atTop, ∀ a ∈ Icc (1/2:ℝ) 2,
      0 < strength p u a ∧ P (strength p u a) ∧
      (4*b-ε)*strength p u a ≤ 2*u*b ∧ 2*u*b ≤ (4*b+ε)*strength p u a := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 hP
  filter_upwards [(strength_limit p 2).eventually (eventually_ge_atTop L),
    (strength_limit p 2).eventually (eventually_gt_atTop (0:ℝ)),
    strength_endpoints p 2 b hε,strength_endpoints p (1/2) b hε]
    with u ht hu h₂ h₁
  intro a ha
  have hl : strength p u 2 ≤ strength p u a := by
    unfold strength
    linarith only [log_le_log (lt_of_lt_of_le (by norm_num) ha.1) ha.2]
  have hh : strength p u a ≤ strength p u (1/2) := by
    unfold strength
    linarith only [log_le_log (by norm_num) ha.1]
  refine ⟨hu.trans_le hl,hL _ (ht.trans hl),?_,?_⟩
  · rcases le_total 0 (4*b-ε) with h|h
    · exact (mul_le_mul_of_nonneg_left hh h).trans h₁.1
    · exact (mul_le_mul_of_nonpos_left hl h).trans h₂.1
  · rcases le_total 0 (4*b+ε) with h|h
    · exact h₂.2.trans (mul_le_mul_of_nonneg_left hl h)
    · exact h₁.2.trans (mul_le_mul_of_nonpos_left hh h)

end Prime

end MathPapers.OneSidedSmoothing
