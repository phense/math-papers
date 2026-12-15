module

public import OneSidedSmoothing.VariationPoint

/-!
# Control of the sine transform at high frequencies
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {v p : ℝ → ℝ} {M t ε : ℝ}

variable {ν : Measure ℝ} {L : ℝ}

theorem Mode.sine_high (h : Mode p ν L v t) (ht : 1 < t) (he : 0 ≤ ε) :
    ε * |(hat v t).im| ≤ ε^2*(‖hat v t‖^2 + bend p ν L t) + kernel ν t + ‖hat p t‖^2 := by
  let z := transverse (hat p t) (hat v t)
  have hn : 0 ≤ bend p ν L t :=
    mul_nonneg (sq_nonneg _) (defect_nonneg _ _ (zero_lt_one.trans ht))
  have hz : z^2 ≤ 2*kernel ν t*bend p ν L t := by
    have hh := h.identity (zero_lt_one.trans ht)
    apply le_of_mul_le_mul_left _ (zero_lt_one.trans ht)
    change t * transverse (hat p t) (hat v t)^2 ≤ _
    rw [← hh,kernel,ite_eq_right ht.not_ge,sub_zero]
    have hl := mul_le_mul_of_nonneg_left (Complex.re_le_norm (paired p ν t)) hn
    rw [norm_paired] at hl ⊢
    field_simp
    linarith only [hl]
  have hc : ε*|z| ≤ ε^2*bend p ν L t + kernel ν t := by
    have hh := twice_cross (l := ε⁻¹) hn (high_kernel ν ht) hz
    rcases he.eq_or_lt with h|h
    · simpa only [← h,zero_mul,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] using high_kernel ν ht
    field_simp at hh
    linarith only [hh,mul_nonneg (sq_nonneg ε) hn]
  have hg : |(hat v t).im| ≤ 2*‖hat p t‖*‖hat v t‖ + |z| :=
    calc
      _ = |(hat v t).im-z+z| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le _ z).trans (add_le_add_left (rotate_error _ _).2 _)
  linarith only [mul_le_mul_of_nonneg_left hg he,hc,sq_nonneg (ε*‖hat v t‖-‖hat p t‖)]

theorem Mode.sine_control (hm : Mode p ν L v t) (hp : Window p) (hn : LawAt ν (first (smooth p))) (ht : 0 < t) (he : 0 ≤ ε) :
    ε * |(hat v t).im| ≤ ε^2*(‖hat v t‖^2 + bend p ν L t) + kernel ν t +
      ‖hat p t‖^2 + Regularity.box 0 1 t * 2 := by
  rcases le_or_gt t 1 with h|h
  · have := hn.1
    have hc := (abs_norm_sub_norm_le (charFun ν t) 1).trans (hn.chord t)
    have hk : -1 ≤ kernel ν t := by
      rw [abs_of_pos ht,norm_one] at hc
      rw [kernel,ite_eq_left h,le_div_iff₀ ht]
      linarith only [(abs_le.mp hc).1,mul_le_mul_of_nonneg_right hp.smooth_window.first_le ht.le]
    rw [Regularity.box,indicator_of_mem (show t ∈ Ioc (0:ℝ) 1 from ⟨ht,h⟩)]
    have hh : 0 ≤ bend p ν L t := mul_nonneg (sq_nonneg _) (defect_nonneg _ _ ht)
    linarith only [hk,mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm (hat v t)) he,
      mul_nonneg (sq_nonneg ε) hh,sq_nonneg (ε*‖hat v t‖-1),sq_nonneg ‖hat p t‖,
      sq_nonneg (ε*‖hat v t‖)]
  · simpa [Regularity.box,h.not_ge] using hm.sine_high h he

end Response

end MathPapers.OneSidedSmoothing
