module

public import OneSidedSmoothing.Expansion
public import OneSidedSmoothing.Shape
public import OneSidedSmoothing.Series

/-!
# Spectral tests from laws and from optimal dilations
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {μ ν : Measure ℝ} {a M : ℝ} {p : ℝ → ℝ}

theorem wave_lipschitz (s t x : ℝ) :
    ‖wave s x - wave t x‖ ≤ |s-t| * |x| := by
  have he : wave s x - wave t x = (wave (s-t) x-1) * wave t x := by
    rw [sub_mul,one_mul,wave, wave,wave,← Complex.exp_add]
    push_cast
    ring_nf
  rw [he,norm_mul,wave_norm,mul_one,wave,mul_comm _ Complex.I, ← Complex.ofReal_mul,
    ← abs_mul,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem amplitude_lipschitz (hμ : LawAt μ a) (s t : ℝ) :
    |amplitude μ s - amplitude μ t| ≤ a * |s-t| := by
  have := hμ.1
  have hi (u : ℝ) : Integrable (wave u) μ :=
    Integrable.of_bound (by unfold wave; fun_prop) 1 (ae_of_all _ fun x ↦ (wave_norm u x).le)
  refine (abs_norm_sub_norm_le (charFun μ s) (charFun μ t)).trans ?_
  rw [show charFun μ s = ∫ x, wave s x ∂μ from charFun_apply_real _,
      show charFun μ t = ∫ x, wave t x ∂μ from charFun_apply_real _,
      ← integral_sub (hi s) (hi t),mul_comm a, ← hμ.2.2.2, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono_ae
    ((hi s).sub (hi t)).norm (hμ.2.2.1.const_mul _)
    (hμ.2.1.mono fun x hx ↦ by simpa [abs_of_nonneg hx] using wave_lipschitz s t x))

theorem test_of_decay (hμ : LawAt μ a) (hM : 1 ≤ M) (ha : a ≤ M)
    (hd : ∀ t, 0 < t → amplitude μ t ≤ M/t) : Test (amplitude μ) M := by
  have := hμ.1
  exact ⟨hM,continuous_charFun.norm,by simp [amplitude],
    fun t ↦ ⟨norm_nonneg _,norm_charFun_le_one t⟩,
    fun s t ↦ (amplitude_lipschitz hμ s t).trans
      (mul_le_mul_of_nonneg_right ha (abs_nonneg _)),hd⟩

theorem window_decay (hp : Window p) (t : ℝ) (ht : 0 < t) :
    amplitude (law (smooth p)) t ≤ 2/(first p*t) := by
  rw [le_div_iff₀ (mul_pos hp.first_pos ht),mul_comm,amplitude,← hp.modulus ht]
  have hh := norm_sub_le (1 : ℂ) (hat p t)
  rw [norm_one] at hh
  linarith [hp.hat_le t]

theorem optimizer_decay (hp : Best p) (ha : 0 < a) (t : ℝ) (ht : 0 < t) :
    amplitude (optimizer p a) t ≤ 2/(a*t) := by
  have hm := hp.1.smooth_window.first_pos
  rw [amplitude,optimizer,dilate,charFun_map_mul]
  refine (window_decay hp.1 _ (mul_pos (div_pos ha hm) ht)).trans ?_
  apply div_le_div_of_nonneg_left (by norm_num) (mul_pos ha ht)
  have he : first (smooth p) ≤ first p := by
    have hh := hp.height
    rw [div_eq_div_iff hp.1.first_pos.ne' pi_pos.ne'] at hh
    nlinarith [mul_le_mul_of_nonneg_right pi_gt_three.le hm.le,hp.1.first_pos]
  field_simp
  exact he

theorem optimizer_test (hp : Best p) :
    Test (amplitude (optimizer p 1)) 2 := by
  refine test_of_decay (hp.1.optimizer_law zero_lt_one).1 (by norm_num) (by norm_num) ?_
  intro t ht
  simpa using optimizer_decay hp zero_lt_one t ht

variable {b : ℝ}

theorem mean_nonneg (hμ : LawAt μ a) : 0 ≤ a := by
  rw [← hμ.2.2.2]
  exact integral_nonneg_of_ae hμ.2.1

theorem surv_conv (hμ : LawAt μ a) (hν : LawAt ν b) (x : ℝ) :
    surv μ x ≤ surv (μ ∗ ν) x := by
  by_cases hx : 0 < x
  · have := hμ.1
    have := hν.1
    have := (hμ.conv hν).1
    rw [surv,surv,indicator_of_mem (mem_Ioi.mpr hx),indicator_of_mem (mem_Ioi.mpr hx)]
    apply ENNReal.toReal_mono (measure_ne_top (μ ∗ ν) (Ioi x))
    have hm : Measurable (fun z : ℝ × ℝ ↦ z.1 + z.2) := by fun_prop
    have he : (μ.prod ν) (Ioi x ×ˢ univ) = μ (Ioi x) := by
      rw [Measure.prod_prod,measure_univ,mul_one]
    rw [Measure.conv,Measure.map_apply hm measurableSet_Ioi,← he]
    apply measure_mono_ae
    have hy : ∀ᵐ z ∂μ.prod ν, 0 ≤ z.2 := Measure.quasiMeasurePreserving_snd.ae hν.2.1
    filter_upwards [hy] with z hz
    exact fun h ↦ lt_add_of_lt_of_nonneg h.1 hz
  · rw [surv_nonpos _ (not_lt.mp hx),surv_nonpos _ (not_lt.mp hx)]

theorem mollify (hμ : LawAt μ a) (hb : 0 < b) (hM : 1 ≤ M)
    (ha : a+b ≤ M) (hd : 2/b ≤ M) :
    ∃ ν, LawAt ν (a+b) ∧ Test (amplitude ν) M ∧ (∀ x, surv μ x ≤ surv ν x) ∧
      ∀ t, amplitude ν t ≤ amplitude μ t := by
  obtain ⟨p,hp⟩ := exists_best
  have := hμ.1
  have hl := (hp.1.optimizer_law hb).1
  have := hl.1
  have hc := hμ.conv hl
  refine ⟨_,hc,test_of_decay hc hM ha ?_,surv_conv hμ hl,?_⟩
  · intro t ht
    rw [amplitude,charFun_conv,norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (norm_charFun_le_one t)).trans ?_
    apply (optimizer_decay hp hb t ht).trans
    rw [show 2/(b*t) = 2/b/t by ring]
    exact div_le_div_of_nonneg_right hd ht.le
  · intro t
    rw [amplitude,charFun_conv,norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_charFun_le_one t)

end Prime

end MathPapers.OneSidedSmoothing
