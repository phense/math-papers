module

public import OneSidedSmoothing.StrengthLimit

/-!
# Sharp lower and upper tests for the continuous expression
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {p : ℝ → ℝ} {a b M u ε : ℝ} {ν : Measure ℝ}

theorem continuous_lower (hp : Best p) (h : ShapeLower p b) (hε : 0 < ε) :
    ∀ᶠ u in atTop, ∀ {a : ℝ} {μ : Measure ℝ}, a ∈ Icc (1/2:ℝ) 2 →
      LawAt μ a → FiniteCost μ → IntegrableOn (logKernel μ) (Ioi 0) →
      4*b + u^2*(√a-√(tuned u))^2 - ε ≤
        u*(u*a + mainSum μ (scale u) - secondMain u) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),strength_uniform p b (half_pos hε) h,
    tuned_control (half_pos hε)] with u hu hl hw
  intro a μ ha hμ fm km
  obtain ⟨hl₀,hp',hl',_⟩ := hl a ha
  have ha' := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) ha.1
  have hs := div_pos hp.1.smooth_window.first_pos ha'
  have hn := hμ.dilate hs
  rw [div_mul_cancel₀ _ ha'.ne'] at hn
  have hh := hp' hn (finiteCost_dilate_and_value hs fm).1 (dilate_K hs fm km).1
  have hd : 4*b-ε/2 ≤ 2*u*shapeChange p (strength p u a) (dilate (first (smooth p)/a) μ) := by
    apply le_of_mul_le_mul_right _ hl₀
    linarith only [hl',mul_le_mul_of_nonneg_left hh hu.le]
  rw [separate_backward hp hu ha' fm km]
  linarith only [hw.2.2 _ ha',hd]

theorem rescale_test (hp : Best p) (ha : a ∈ Icc (1/2:ℝ) 1)
    (hn : LawAt ν (first (smooth p))) (hc : ∀ᵐ y ∂ν, y ∈ Icc (0:ℝ) 1)
    (hf : Test (amplitude ν) M) :
    LawAt (dilate (a/first (smooth p)) ν) a ∧
    (∀ᵐ y ∂dilate (a/first (smooth p)) ν, y ∈ Icc (0:ℝ) 8) ∧
    Test (amplitude (dilate (a/first (smooth p)) ν)) (2*M) := by
  have ha' := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) ha.1
  have hm := hp.1.smooth_window.first_pos
  have hs := div_pos ha' hm
  have hb := hn.dilate hs
  rw [div_mul_cancel₀ _ hm.ne'] at hb
  refine ⟨hb,?_,?_⟩
  · have hh : a/first (smooth p) ≤ 8 :=
      (div_le_iff₀ hm).mpr (by linarith only [hp.mean_lower,ha.2])
    let T (x : ℝ) := a/first (smooth p)*x
    have ht : Measurable T := by unfold T; fun_prop
    refine (ae_map_iff ht.aemeasurable measurableSet_Icc).mpr ?_
    filter_upwards [hc] with x hx
    exact ⟨mul_nonneg hs.le hx.1, (mul_le_of_le_one_right hs.le hx.2).trans hh⟩
  · refine test_of_decay hb (by linarith only [hf.size]) (by linarith only [hf.size,ha.2]) ?_
    intro t ht
    rw [amplitude,dilate,charFun_map_mul]
    refine (hf.decay _ (mul_pos hs ht)).trans ?_
    rw [← div_div]
    refine div_le_div_of_nonneg_right ?_ ht.le
    rw [div_le_iff₀ hs,← mul_div_assoc,le_div_iff₀ hm]
    linarith only [mul_le_mul_of_nonneg_left hp.1.smooth_window.first_le
      (zero_le_one.trans hf.size),mul_le_mul_of_nonneg_left ha.1 (zero_le_one.trans hf.size)]

theorem continuous_upper (hp : Best p) (h : ShapeUpper p b) (hε : 0 < ε) :
    ∃ M : ℝ, ∀ᶠ u in atTop, ∃ μ : Measure ℝ, LawAt μ (tuned u) ∧
      (∀ᵐ y ∂μ, y ∈ Icc (0:ℝ) 8) ∧ Test (amplitude μ) M ∧
      u*(u*tuned u + mainSum μ (scale u) - secondMain u) ≤ 4*b + ε := by
  obtain ⟨M,hM⟩ := h
  refine ⟨2*M,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),strength_uniform p b (half_pos hε) hM,
    tuned_control (half_pos hε)] with u hu hl hw
  obtain ⟨ha,hw',_⟩ := hw
  have ha' := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) ha.1
  obtain ⟨hl₀,⟨ν,hn,hc,hf,hh⟩,_,hl'⟩ := hl _ ⟨ha.1,by linarith only [ha.2]⟩
  have hd : 2*u*shapeChange p (strength p u (tuned u)) ν ≤ 4*b+ε/2 := by
    apply le_of_mul_le_mul_right _ hl₀
    linarith only [hl',mul_le_mul_of_nonneg_left hh hu.le]
  obtain ⟨hi,hj,hk⟩ := rescale_test hp ha hn hc hf
  have := hn.1
  refine ⟨_,hi,hj,hk,?_⟩
  rw [separate_forward hp hu ha' (hf.finite hn) hf.log_integrable]
  linarith only [hd,hw']

end Prime

end MathPapers.OneSidedSmoothing
