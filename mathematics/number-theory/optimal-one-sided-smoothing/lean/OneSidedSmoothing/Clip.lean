module

public import OneSidedSmoothing.Level

/-!
# An explicit projected step on the simplex of L² densities
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

/-- Pointwise projection with a scalar offset yet to be determined. -/
def clip (s : ℝ → ℝ) (b : ℝ) : ℝ → ℝ :=
  (Ioo (0 : ℝ) 1).indicator (fun x ↦ max (s x - potential s x/1000 - b) 0)

def clipMass (s : ℝ → ℝ) (b : ℝ) := ∫ x, clip s b x

variable {p s : ℝ → ℝ}

theorem clip_nn (s : ℝ → ℝ) (b x : ℝ) : 0 ≤ clip s b x :=
  indicator_nonneg (fun _ _ ↦ le_max_right _ _) x

theorem clip_off (s : ℝ → ℝ) (b x : ℝ) (hx : x ∉ Ioo (0 : ℝ) 1) : clip s b x = 0 :=
  indicator_of_notMem hx _

theorem Window.rest_le (hs : Window s) {x : ℝ} (hx : 0 ≤ x) : |rest s x| ≤ level s := by
  linarith [hs.majorant hx, hs.square_ge_one]

theorem Window.clip_both (hs : Window s) (b : ℝ) : Both (clip s b) := by
  let c := level s + |b|
  have hm := hs.l1.aemeasurable
  have hn := hs.rest_continuous.aemeasurable (μ := volume)
  have he : AEStronglyMeasurable (clip s b) volume := by
    refine AEMeasurable.aestronglyMeasurable (AEMeasurable.indicator ?_ measurableSet_Ioo)
    unfold potential
    exact ((hm.sub (((hm.div_const 2).add hn).div_const 1000)).sub
      aemeasurable_const).max aemeasurable_const
  have hh : ∀ᵐ x, ‖clip s b x‖ ≤ ‖s x + c * flat x‖ := by
    refine ae_of_all _ fun x ↦ ?_
    by_cases h : x ∈ Ioo (0 : ℝ) 1
    · have ht := hs.rest_le h.1.le
      rw [Real.norm_eq_abs,abs_of_nonneg (clip_nn _ _ _),Real.norm_eq_abs]
      refine le_trans ?_ (le_abs_self _)
      rw [clip, indicator_of_mem h,flat,indicator_of_mem h, mul_one, potential]
      unfold c
      apply max_le <;> linarith [hs.nn x,abs_nonneg (rest s x),neg_le_abs (rest s x),
        abs_nonneg b,neg_le_abs b]
    · rw [clip_off s b x h,norm_zero]
      exact norm_nonneg _
  exact ⟨(hs.l1.add (flat_window.l1.const_mul c)).mono he hh,
    (hs.l2.add (flat_window.l2.const_mul c)).of_le he hh⟩

theorem Window.clip_continuous (hs : Window s) : Continuous (clipMass s) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ ?_).continuous
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,clipMass]
  rw [← integral_sub (hs.clip_both a).l1 (hs.clip_both b).l1]
  have hi := ((hs.clip_both a).l1.sub (hs.clip_both b).l1).abs
  calc
    _ ≤ ∫ x, |clip s a x - clip s b x| := abs_integral_le_integral_abs
    _ ≤ ∫ x, |a-b| * flat x := by
      refine integral_mono hi (flat_window.l1.const_mul _) (fun x ↦ ?_)
      change |clip s a x - clip s b x| ≤ _
      by_cases h : x ∈ Ioo (0 : ℝ) 1
      · rw [clip,clip,indicator_of_mem h,indicator_of_mem h,flat,indicator_of_mem h,mul_one]
        refine (abs_max_sub_max_le_abs _ _ _).trans ?_
        rw [show s x - potential s x/1000 - a - (s x - potential s x/1000 - b) = b-a by ring,
          abs_sub_comm]
      · simp [clip_off _ _ _ h,flat_window.off _ h]
    _ = _ := by rw [integral_const_mul, flat_window.mass,mul_one]

theorem Window.clip_exists (hs : Window s) : ∃ b : ℝ, clipMass s b = 1 := by
  let c := level s + 1
  have hc : 0 ≤ c := by unfold c; linarith [hs.rest_le (x := 0) le_rfl,abs_nonneg (rest s 0)]
  have hl : clipMass s c ≤ 1 := by
    refine (integral_mono (hs.clip_both c).l1 hs.l1 (fun x ↦ ?_)).trans_eq hs.mass
    by_cases h : x ∈ Ioo (0 : ℝ) 1
    · rw [clip,indicator_of_mem h, potential]
      refine max_le ?_ (hs.nn _)
      unfold c
      linarith [neg_le_abs (rest s x),hs.rest_le h.1.le,hs.nn x,abs_nonneg (rest s x)]
    · rw [clip_off _ _ _ h]; exact hs.nn _
  have hu : 1 ≤ clipMass s (-c) := by
    rw [← flat_window.mass]
    refine integral_mono flat_window.l1 (hs.clip_both (-c)).l1 (fun x ↦ ?_)
    by_cases h : x ∈ Ioo (0 : ℝ) 1
    · rw [flat,indicator_of_mem h,clip,indicator_of_mem h,potential]
      refine le_max_of_le_left ?_
      unfold c
      linarith [le_abs_self (rest s x),hs.rest_le h.1.le,hs.nn x,abs_nonneg (rest s x)]
    · rw [flat_window.off x h]; exact clip_nn _ _ _
  obtain ⟨b,_,hb⟩ := intermediate_value_Icc' (neg_le_self hc) hs.clip_continuous.continuousOn
    (show (1 : ℝ) ∈ Icc _ _ from ⟨hl,hu⟩)
  exact ⟨b,hb⟩

theorem Window.clip_window (hs : Window s) {b : ℝ} (hb : clipMass s b = 1) :
    Window (clip s b) :=
  ⟨hs.clip_both b,clip_nn _ _,clip_off _ _,hb⟩

/-- Choose a mass-preserving offset using only the current window. -/
def project (s : {f : ℝ → ℝ // Window f}) : {f : ℝ → ℝ // Window f} :=
  ⟨clip s.1 s.2.clip_exists.choose, s.2.clip_window s.2.clip_exists.choose_spec⟩

def iterate (n : ℕ) : {f : ℝ → ℝ // Window f} := project^[n] ⟨flat, flat_window⟩

theorem iterate_step (n : ℕ) : iterate (n+1) = project (iterate n) :=
  Function.iterate_succ_apply' _ _ _

end MathPapers.OneSidedSmoothing
