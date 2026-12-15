module

public import OneSidedSmoothing.ResponseMode

/-!
# The pointwise quadratic limit along a moving sequence of laws
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {ι : Type*} {l : Filter ι} {p v : ℝ → ℝ} {ν : ι → Measure ℝ}
  {L : ι → ℝ} {w : ι → ℝ → ℝ} {t : ℝ}

theorem paired_limit (hL : Tendsto L l atTop)
    (hv : Tendsto (fun n ↦ hat (w n) t) l (𝓝 (hat v t)))
    (h : ∀ᶠ n in l, Mode p (ν n) (L n) (w n) t) :
    Tendsto (fun n ↦ paired p (ν n) t) l (𝓝 (radius p t:ℂ)) := by
  have hh := Complex.continuous_ofReal.continuousAt.tendsto.comp hL.inv_tendsto_atTop
  have ht := (hh.mul ((hv.const_mul (conj (phase (hat p t)))).const_mul (t:ℂ))).add_const
    (radius p t:ℂ)
  rw [Complex.ofReal_zero,zero_mul,zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [h,hL.eventually (eventually_gt_atTop 0)] with n hn h₀
  simp only [Function.comp_apply,Pi.inv_apply,Complex.ofReal_inv]
  rw [← hn,inv_mul_cancel_left₀ (by exact_mod_cast h₀.ne' : (L n:ℂ) ≠ 0),sub_add_cancel]

theorem bend_limit (hp : Best p) (ht : 0 < t) (hL : Tendsto L l atTop)
    (hv : Tendsto (fun n ↦ hat (w n) t) l (𝓝 (hat v t)))
    (h : ∀ᶠ n in l, Mode p (ν n) (L n) (w n) t) :
    Tendsto (fun n ↦ bend p (ν n) (L n) t) l (𝓝 (form p v t)) := by
  have he := paired_limit hL hv h
  have hh := he.norm.add (Complex.continuous_re.continuousAt.tendsto.comp he)
  have hn := radius_pos hp ht
  rw [Complex.norm_real,Real.norm_of_nonneg hn.le,Complex.ofReal_re,← two_mul] at hh
  have ht' := (Complex.continuous_im.continuousAt.tendsto.comp
    (hv.const_mul (conj (phase (hat p t))))).pow 2
  have hl := (ht'.const_mul t).div hh (by positivity)
  rw [form,factor,div_mul_eq_mul_div]
  refine hl.congr' ?_
  filter_upwards [h,hh.eventually (lt_mem_nhds (by positivity : 0 < 2*radius p t))]
    with n hn' hh'
  exact (div_eq_iff hh'.ne').mpr (hn'.identity ht).symm

theorem first_defect_limit (hp : Best p) (ht : 0 < t) (hL : Tendsto L l atTop)
    (hv : Tendsto (fun n ↦ hat (w n) t) l (𝓝 (hat v t)))
    (h : ∀ᶠ n in l, Mode p (ν n) (L n) (w n) t) :
    Tendsto (fun n ↦ L n * defect p (ν n) t) l (𝓝 0) := by
  refine ((bend_limit hp ht hL hv h).div_atTop hL).congr' ?_
  filter_upwards [hL.eventually (eventually_gt_atTop 0)] with n hn
  rw [bend]
  field_simp

theorem fee_limit (hL : Tendsto L l atTop)
    (hv : Tendsto (fun n ↦ hat (w n) t) l (𝓝 (hat v t)))
    (h : ∀ᶠ n in l, Mode p (ν n) (L n) (w n) t) :
    Tendsto (fun n ↦ kernel (ν n) t) l (𝓝 (kernel (law (smooth p)) t)) := by
  have hh := (paired_limit hL hv h).norm
  rw [Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ radius p t from norm_nonneg _)] at hh
  simpa only [kernel,norm_paired,radius] using (hh.sub_const (if t ≤ 1 then 1 else 0)).div_const t

theorem rebate_limit {s : ι → Sample p} (hp : Best p) (ht : 0 < t)
    (hL : Tendsto (fun n ↦ (s n).L) l atTop)
    (hv : Tendsto (fun n ↦ hat (s n).signal t) l (𝓝 (hat v t))) :
    Tendsto (fun n ↦ (s n).L * logRebate (s n).ν (law (smooth p)) (s n).u t)
      l (𝓝 (adjusted p v t)) := by
  have hd := first_defect_limit hp ht hL hv
    (Eventually.of_forall (fun n ↦ (s n).mode hp.1 ht))
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hv
  have hi := Complex.continuous_im.continuousAt.tendsto.comp hv
  have hg := Complex.continuous_re.continuousAt.tendsto.comp
    (hv.const_mul (conj (phase (hat p t))))
  have hh := ((hr.const_mul (log t)).add (hi.const_mul (π/2))).sub
    ((hd.add hg).const_mul (log t))
  rw [zero_add] at hh
  refine hh.congr fun n ↦ ?_
  have he := ((s n).mode hp.1 ht).split ht
  simp only [Function.comp_apply,logRebate,logKernel]
  change log t * (hat (s n).signal t).re + π/2*(hat (s n).signal t).im -
    log t*((s n).L * defect p (s n).ν t + linearTerm p (s n).signal t) = _
  rw [← he,(s n).transform,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
  ring

end Response

end MathPapers.OneSidedSmoothing
