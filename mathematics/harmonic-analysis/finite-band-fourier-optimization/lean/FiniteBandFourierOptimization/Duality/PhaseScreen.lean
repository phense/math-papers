-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.PhaseScreen. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Duality.CompactScreen

/-!
# The phase of the optimizer with a contractive frequency cutoff
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Plane

open Response (slide slide_hat)

variable {p f : ℝ → ℝ} {a r T L t x : ℝ} {q : ℝ → ℂ}

def phased (p f : ℝ → ℝ) (t : ℝ) := phaseTest p t * hat f t
def rescale (r : ℝ) (q : ℝ → ℂ) (t : ℝ) := q (r*t)

theorem phase_chord (hp : Window p) (ht : 0 < t) :
    ‖phaseTest p t-1‖ ≤ 2*t*first (smooth p) := by
  let z := charFun (law (smooth p)) t
  have hh : phaseTest p t * z = (‖z‖:ℂ) := hp.norming ht
  have hb : ‖z-1‖ ≤ t*first (smooth p) := by
    simpa only [abs_of_pos ht] using hp.smooth_window.at_first.chord t
  have he := dist_triangle (phaseTest p t) (phaseTest p t*z) 1
  simp only [dist_eq_norm] at he
  have hi : ‖(‖z‖:ℂ)-1‖ = |‖z‖-1| := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [norm_sub_rev (phaseTest p t) (phaseTest p t*z),← mul_sub_one,norm_mul,phaseTest_norm,one_mul,hh,hi] at he
  have hx := abs_norm_sub_norm_le z 1
  rw [norm_one] at hx
  linarith

theorem SignedKernel.screen (hf : SignedKernel f T) (hp : Window p) :
    Screen (phased p f) T (2*first (smooth p)+first f) := by
  have hc := continuous_hat hp.l1
  have hd := continuous_hat hf.l1
  refine ⟨by unfold phased phaseTest;fun_prop,?_,?_,?_⟩
  · intro t
    rw [phased,norm_mul,phaseTest_norm,one_mul]
    exact hf.norm _
  · intro t ht
    rw [phased,hf.support _ (ht.le.trans (le_abs_self t)),mul_zero]
  intro t ht
  have he := dist_triangle (phased p f t) (phaseTest p t) 1
  simp only [dist_eq_norm] at he
  rw [phased,← mul_sub_one,norm_mul,phaseTest_norm,one_mul] at he
  have hc' := hf.chord t
  rw [abs_of_pos ht] at hc'
  rw [phased]
  linarith [phase_chord hp ht]

theorem SignedKernel.bill (hf : SignedKernel f T) (hp : Best p) (hx : 0 ≤ x) :
    IntegrableOn (line (phased p f) x) (Ioi 0) ∧
    J (law (smooth p)) - π*level p*(x+first f-first (smooth p)) ≤
      Plane.bill (phased p f) x := by
  have he : line (phased p f) x = pricing p (slide x f) := by
    funext t
    simp only [line,evaluation,phased,pricing,slide_hat]
    rw [mul_assoc,mul_comm (hat f t)]
  rw [Plane.bill,he,← hf.toUnitMass.shift]
  exact (hf.feasible hx).supporting hp

theorem Screen.rescale (h : Screen q T L) (hr : 0 < r) :
    Screen (Plane.rescale r q) (T/r) (r*L) := by
  have hh := h.measurable
  refine ⟨by unfold Plane.rescale;fun_prop,fun _ ↦ h.norm _,?_,?_⟩
  · intro t ht
    exact h.off _ ((div_lt_iff₀' hr).mp ht)
  intro t ht
  rw [mul_left_comm,← mul_assoc]
  exact h.near _ (mul_pos hr ht)

theorem rescale_bill (hr : 0 < r) (hi : IntegrableOn (line q (x/r)) (Ioi 0)) :
    bill (rescale r q) x = bill q (x/r) - log r := by
  obtain ⟨hj,he⟩ := charge_integral one_pos (inv_pos.mpr hr)
  have hc : IntegrableOn (fun t ↦ line q (x/r) (r*t)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff _ _ hr,mul_zero]
    exact hi
  have hb : line (rescale r q) x = fun t ↦ r*line q (x/r) (r*t) + charge 1 r⁻¹ t := by
    funext t
    have hh : r*t ≤ 1 ↔ t ≤ r⁻¹ := by rw [mul_comm,← le_div_iff₀ hr,one_div]
    have hw : wave (r*t) (x/r) = wave t x := by
      unfold wave
      rw [← Complex.ofReal_mul,← Complex.ofReal_mul,show r*t*(x/r)=t*x by field_simp]
    simp only [line,evaluation,rescale,hw,hh,charge]
    rw [div_mul_eq_div_div,mul_div_assoc',mul_div_cancel₀ _ hr.ne']
    ring
  rw [bill,bill,hb,integral_add (hc.const_mul r) hj,he,integral_const_mul,
    integral_comp_mul_left_Ioi _ _ hr,mul_zero,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hr.ne',
    one_mul,div_one,log_inv,sub_eq_add_neg]

end Plane

end MathPapers.FiniteBandFourierOptimization
