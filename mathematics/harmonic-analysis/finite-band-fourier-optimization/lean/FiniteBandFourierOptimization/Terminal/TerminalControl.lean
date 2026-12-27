-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.TerminalControl and OneSidedSmoothing.SpectralTest. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Terminal.BandEnvelope

/-!
# Global Lipschitz control of the optimal terminal modulus
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {ν μ : Measure ℝ} {a s T U : ℝ}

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
    |‖charFun μ s‖ - ‖charFun μ t‖| ≤ a * |s-t| := by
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

/-- An optimizer at the larger cutoff must improve the modulus somewhere
in the intervening band, allowing equality. -/
theorem crossing (hn : Solves ν 1 T) (hm : Solves μ 1 U) (ht : 0 < T) (hu : T < U) :
    ∃ t ∈ Ioo T U, ‖charFun μ t‖ ≤ ‖charFun ν t‖ := by
  let f (z : ℝ) := (∫ t in (0:ℝ)..z, lossFromPoint μ t) -
    ∫ t in (0:ℝ)..z, lossFromPoint ν t
  let g (t : ℝ) := lossFromPoint μ t - lossFromPoint ν t
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f (g x) x :=
    (trial_derivative hm.law hx).sub (trial_derivative hn.law hx)
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope f g hu
    (fun z hz ↦ (hd z (ht.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz ↦ hd z (ht.trans hz.1))
  have hl : 0 ≤ f T := sub_nonneg.mpr <| (hn.trial_exact ht).symm.le.trans <|
    trial_integral hm.law ht
  have hr : f U ≤ 0 := sub_nonpos.mpr <| (hm.trial_exact (ht.trans hu)).symm.le.trans <|
    trial_integral hn.law (ht.trans hu)
  have hg := he.le.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hr.trans hl)) (sub_nonneg.mpr hu.le))
  rw [show g x = (‖charFun μ x‖ - ‖charFun ν x‖)/x by
    unfold g lossFromPoint;rw [← sub_div,sub_sub_sub_cancel_right]] at hg
  rw [div_le_iff₀ (ht.trans hx.1),zero_mul] at hg
  exact ⟨x,hx,sub_nonpos.mp hg⟩

theorem normalized_price (ht : 0 < T) (hu : T ≤ U) :
    (1-terminal U)/U ≤ (1-terminal T)/T := by
  rcases hu.eq_or_lt with rfl|hu
  · exact le_rfl
  have hz := affine_bound ht (ht.trans hu)
  have hy := affine_bound (ht.trans hu) ht
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hu)
  rw [show 1-terminal T = -(terminal T-1) by ring,show 1-terminal U = -(terminal U-1) by ring,
    neg_div,neg_div]
  linarith only [hz,hy]

theorem terminal_range (ht : 0 < T) :
    0 ≤ terminal T ∧ terminal T ≤ 1 ∧ 1-terminal T ≤ T := by
  have he := price_interval (selected_solves T) ht
  have h := (selected_solves T).law.1
  exact ⟨norm_nonneg _,norm_charFun_le_one _,he.2.trans (min_le_right _ _)⟩

theorem terminal_diff (ht : 0 < T) (hu : T < U) : |terminal U-terminal T| ≤ U-T := by
  have hm := ht.trans hu
  obtain ⟨t,hx,hl⟩ := crossing (selected_solves T) (selected_solves U) ht hu
  apply abs_le.mpr
  constructor
  · have hb := (div_le_div_iff₀ hm ht).mp (normalized_price ht hu.le)
    have hc := mul_le_mul_of_nonneg_right (terminal_range ht).2.2 (sub_nonneg.mpr hu.le)
    apply le_of_mul_le_mul_left _ ht
    linarith only [hb,hc]
  have h₁ := amplitude_lipschitz (selected_solves T).law t T
  have h₂ := amplitude_lipschitz (selected_solves U).law U t
  rw [one_mul,abs_of_pos (sub_pos.mpr hx.1)] at h₁
  rw [one_mul,abs_of_pos (sub_pos.mpr hx.2)] at h₂
  unfold terminal
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).2,hl]

theorem terminal_lipschitz : LipschitzOnWith 1 terminal (Ioi (0:ℝ)) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  simp only [Real.dist_eq,NNReal.coe_one,one_mul]
  rcases lt_trichotomy x y with h|rfl|h
  · rw [abs_sub_comm,abs_sub_comm x,abs_of_pos (sub_pos.mpr h)]
    exact terminal_diff hx h
  · simp
  rw [abs_of_pos (sub_pos.mpr h)]
  exact terminal_diff hy h

end Cutoff

end MathPapers.FiniteBandFourierOptimization
