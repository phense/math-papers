-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.CompactPrice. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Duality.ScreenAverage
public import FiniteBandFourierOptimization.Duality.PhaseScreen

/-!
# Explicit affine minorants at every positive price and finite bandwidth
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Plane

variable {p : ℝ → ℝ} {a b T η : ℝ} {μ : Measure ℝ}

def compactPhase (p : ℝ → ℝ) (b T : ℝ) :=
  let r := b / first (smooth p)
  rescale r (phased p (standard (r*T)))

def intercept (b T : ℝ) := fullValue - log b + 1 - 2*π/T/b
def penalty (b T : ℝ) := 2*b + 2*π/T

theorem compact_screen (hp : Window p) (hb : 0 < b) (hT : 0 < T) :
    Screen (compactPhase p b T) T (penalty b T) := by
  have hm := hp.smooth_window.first_pos
  have hr := div_pos hb hm
  have hs := ((standard_kernel (mul_pos hr hT)).screen hp).rescale hr
  rw [mul_div_cancel_left₀ _ hr.ne',standard_first (mul_pos hr hT)] at hs
  unfold compactPhase penalty
  have he : b / first (smooth p) * (2 * first (smooth p) + 2*π/(b/first (smooth p)*T)) =
      2*b+2*π/T := by field_simp
  rw [he] at hs
  exact hs

theorem compact_minorant (hp : Best p) (hb : 0 < b) (hT : 0 < T) :
    ∀ x ≥ 0, intercept b T + (-1/b)*x ≤ bill (compactPhase p b T) x := by
  intro x hx
  have hm := hp.1.smooth_window.first_pos
  have hr := div_pos hb hm
  obtain ⟨hi,he⟩ := (standard_kernel (mul_pos hr hT)).bill hp (div_nonneg hx hr.le)
  unfold compactPhase
  rw [rescale_bill hr hi]
  refine le_trans (le_of_eq ?_) (sub_le_sub_right he (log _))
  have hl : π*level p = 1/first (smooth p) := (eq_div_iff hm.ne').mpr hp.level_identity
  rw [intercept,hp.value_eq,optimalValue,hl,standard_first (mul_pos hr hT),
    log_div hb.ne' hm.ne']
  field_simp
  ring

theorem balanced_price (h : 0 < a+2*π/T) :
    intercept (a+2*π/T) T + (-1/(a+2*π/T))*a = fullValue-log (a+2*π/T) := by
  unfold intercept
  rw [neg_div,neg_mul,one_div,inv_mul_eq_div,← sub_eq_add_neg,sub_sub,← add_div,
    add_comm (2*π/T),div_self h.ne',add_sub_cancel_right]

theorem short_lower (hm : LawAt μ a) (ha : 0 ≤ a) (hT : 1 ≤ T) :
    fullValue-log (a+2*π/T) ≤ shortCost μ T := by
  obtain ⟨p,hp⟩ := exists_best
  have ht := one_pos.trans_le hT
  have hb : 0 < a+2*π/T := by positivity
  rw [← balanced_price hb]
  exact (compact_screen hp.1 hb ht).minorant hT hm (compact_minorant hp hb ht)

end Plane

end MathPapers.FiniteBandFourierOptimization
