-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.TerminalRate. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Terminal.TerminalIntegral

/-!
# A quantitative endpoint estimate from extrapolating the price line
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {T x : ℝ}

theorem log_barrier (hx : 0 ≤ x) (hu : x < 1) :
    x^2/2 ≤ -log (1-x) - x := by
  let f (z : ℝ) := -log (1-z)-z-z^2/2
  have hd (z : ℝ) (hz : z < 1) : HasDerivAt f (z^2/(1-z)) z := by
    have hh := sub_pos.mpr hz
    unfold f
    convert ((((hasDerivAt_id' z).const_sub 1).log hh.ne').neg.sub (hasDerivAt_id' z)).sub
      (((hasDerivAt_id' z).pow 2).div_const 2) using 1
    norm_num
    field_simp
    ring
  have hm : MonotoneOn f (Iio 1) := monotoneOn_of_hasDerivWithinAt_nonneg
    (convex_Iio _) (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz ↦ (hd z (interior_subset hz)).hasDerivWithinAt)
    (fun _ hz ↦ div_nonneg (sq_nonneg _) (sub_nonneg.mpr (le_of_lt (mem_Iio.mp
      (interior_subset hz)))))
  have he := hm one_pos hu hx
  simpa [f,sub_nonneg] using he

theorem terminal_lt_one (ht : 0 < T) : terminal T < 1 := by
  have he := (price_interval (selected_solves T) ht).1
  exact sub_pos.mp (lt_of_lt_of_le (by positivity) he)

theorem terminal_remainder (ht : 0 < T) :
    (terminal T)^2/2 ≤ -log (1-terminal T)-terminal T ∧
    -log (1-terminal T)-terminal T ≤ ∫ t in Ioi T, terminal t/t := by
  have ha := terminal_lt_one ht
  have hh := sub_pos.mpr ha
  have hp := div_pos ht hh
  have hb := affine_bound ht hp
  have he : (T/(1-terminal T)-T) * ((terminal T-1)/T) = -terminal T := by
    field_simp
    ring
  rw [he] at hb
  have hc := (relative_bounds hp).2
  rw [log_div ht.ne' hh.ne'] at hc
  rw [(terminal_tail ht).2]
  exact ⟨log_barrier (terminal_range ht).1 ha,by linarith only [hb,hc]⟩

theorem terminal_bound (ht : 0 < T) : (terminal T)^2 ≤ 4*π/T := by
  obtain ⟨ha,hb⟩ := terminal_remainder ht
  rw [(terminal_tail ht).2] at hb
  rw [show 4*π/T = 2*(2*π/T) by ring]
  linarith only [ha,hb,(relative_error ht).2]

theorem terminal_limit : Tendsto terminal atTop (𝓝 0) := by
  have hh : Tendsto (fun t ↦ terminal t ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((eventually_gt_atTop 0).mono fun _ ht ↦ terminal_bound ht)
      (tendsto_const_nhds.div_atTop tendsto_id)
  have he := hh.sqrt
  rw [sqrt_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact sqrt_sq (terminal_range ht).1

end Cutoff

end MathPapers.FiniteBandFourierOptimization
