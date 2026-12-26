module

public import OneSidedSmoothing.Histogram
public import OneSidedSmoothing.ImprovedBracket
public import OneSidedSmoothing.Height

/-!
# A finite family approximating the free optimum with a quadratic mesh error
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


variable {p : ℝ → ℝ} {a s : ℝ} {N : ℕ}

theorem scaled_square (hp : Window p) (s : ℝ) :
    Integrable (fun x ↦ x^2) (dilate s (law p)) ∧
    (∫ x, x^2 ∂dilate s (law p)) = s^2 * (2*first p*first (smooth p)) := by
  have hh : Measurable (fun x : ℝ ↦ s*x) := by fun_prop
  have he : (fun x : ℝ ↦ x^2) ∘ (fun x : ℝ ↦ s*x) = fun x ↦ s^2*x^2 := by
    funext x
    exact mul_pow _ _ 2
  rw [dilate,integrable_map_measure (by fun_prop) hh.aemeasurable,he,
    integral_map hh.aemeasurable (by fun_prop)]
  simp only [mul_pow,integral_const_mul,LogModulus.second_moment hp]
  exact ⟨(LogModulus.power_int hp 2).const_mul _,trivial⟩

theorem mix_scaled (hp : Window p) (hs : 0 < s) :
    mixUniform (dilate s (law p)) (s*first p) = dilate s (law (smooth p)) := by
  have hl := hp.at_first.dilate hs
  have hm := mul_pos hs hp.first_pos
  have := (hl.mix_law hm (scaled_square hp s).1).1
  have := (hp.smooth_window.at_first.dilate hs).1
  apply Measure.ext_of_charFun
  funext t
  by_cases ht : t = 0
  · subst t
    simp
  have he := hl.mix_transform hm t
  rw [dilate,charFun_map_mul,hp.char] at he
  rw [dilate,dilate,charFun_map_mul]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_ne_zero hm.ne' ht))
  rw [he,← hp.transform]
  ring_nf

theorem length_data (hp : Best p) (ha : 0 < a) :
    0 < a / first (smooth p) ∧ a / first (smooth p) < 6*a ∧
      a / first (smooth p) * first p = π*a/2 := by
  have hm := hp.1.smooth_window.first_pos
  have hd := hp.1.first_pos
  have he : a / first (smooth p) = π*level p*a := by
    rw [div_eq_iff hm.ne']
    linarith only [congrArg (fun z ↦ a*z) hp.level_identity]
  refine ⟨div_pos ha hm,?_,?_⟩
  · rw [he]
    have hi := (LogModulus.level_interval hp).2
    nlinarith [mul_lt_mul_of_pos_right (show π * level p < 6 by
      nlinarith [Real.pi_lt_d4,pi_pos]) ha]
  · have hh := hp.height
    rw [div_eq_div_iff hd.ne' pi_pos.ne'] at hh
    field_simp
    linarith

theorem scaled_support (hp : Window p) (hs : 0 < s) (hN : s ≤ N) :
    ∀ᵐ x ∂dilate s (law p), x ∈ Ico (0:ℝ) N := by
  unfold dilate
  refine (ae_map_iff (by fun_prop : AEMeasurable (fun x : ℝ ↦ s*x) (law p))
    (show MeasurableSet {x : ℝ | x ∈ Ico (0:ℝ) N} from measurableSet_Ico)).mpr ?_
  filter_upwards [hp.support] with x hx
  exact ⟨(mul_pos hs hx.1).le,(mul_lt_of_lt_one_right hs hx.2).trans_le hN⟩

/-- At every prescribed mean a, some law of lengths on a grid extending
to 6a gives no larger cost. Its excess mean after mixing is at most 1/(4πa). -/
theorem finite_comparison (ha : 0 < a) (hN : 6*a ≤ N) :
    ∃ c : ℕ → ℝ, Weights N c ∧ mean N c = π*a/2 ∧ second N c ≤ π*a^2+1/4 ∧
      J (mixUniform (grid N c) (mean N c)) ≤ seriesValue - log a := by
  obtain ⟨p,hp⟩ := exists_best
  obtain ⟨hs,hb,hd⟩ := length_data hp ha
  have hl := hp.1.at_first.dilate hs
  have := hl.1
  have hx := scaled_support hp.1 hs (hb.le.trans hN)
  obtain ⟨hi,he⟩ := scaled_square hp.1 (a / first (smooth p))
  refine ⟨_,rounded_weights hx,?_,?_,?_⟩
  · rw [rounded_mean hx,hl.2.2.2,hd]
  · apply (rounded_second hx hi).trans
    rw [he]
    have hm := hp.1.smooth_window.first_pos
    have hu : (a / first (smooth p))^2*(2*first p*first (smooth p)) =
        2*(a / first (smooth p)*first p)*a := by field_simp
    rw [hu,hd]
    exact le_of_eq (by ring)
  · rw [rounded_mean hx,hl.2.2.2]
    refine (contraction hl (mul_pos hs hp.1.first_pos) hi hx).trans ?_
    rw [mix_scaled hp.1 hs,hp.series_eq]
    exact (hp.1.optimizer_law ha).2.2.le

end Histogram

end MathPapers.OneSidedSmoothing
