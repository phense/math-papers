-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Sharp
import Mathlib.Tactic

/-!
# A necessary cancellation estimate at the exponent 3/4

On the arcs one uses only their volume and the linear bound. The complementary
fourth moment controls the first absolute moment on the rest of the interval.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter MeasureTheory Topology Set PaperLib.ArithmeticFunction

theorem Localization.first_arcs (b : Localization) :
    Tendsto (fun N ↦ firstMass N (arcs N)) atTop (𝓝 0) := by
  have ht := (H_inverse_power 10 (by decide)).const_mul (8 * b.C)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ first_nonneg _ _) ?_ ht
  filter_upwards [eventually_ge_atTop 1,H_tendsto.eventually (eventually_ge_atTop 2)] with N hn hw
  have hp := H_pos hn
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  have he := arc_integral_bound hn hw (f := fun x ↦ |U N x|)
    (show 0 ≤ 4 * b.C from mul_nonneg (by norm_num) b.pos.le)
    (fun x hx ↦ by rw [abs_abs]; exact b.uniform hn (arcs_unit hn hx))
  simp only [U, abs_div, Nat.abs_cast, integral_div, mul_div_cancel₀ _ hn'.ne'] at he
  have hpow : (N : ℝ)^(3/4 : ℝ) = H N ^ 12 := by
    rw [H,← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
    norm_num
  rw [firstMass,hpow]
  refine (div_le_div_of_nonneg_right ((le_abs_self _).trans he) (by positivity : 0 ≤ H N ^ 12)).trans_eq ?_
  field_simp
  ring

theorem Upper.first_rest (h : Upper) :
    Tendsto (fun N ↦ firstMass N (rest N)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun _ ↦
    ha.trans_le (first_nonneg _ _), ?_⟩
  intro ε hε
  have ht := h.rest_limit.div_const ((ε/2)^3)
  rw [zero_div] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε))] with N he
  refine (first_bound N (measurable_rest N) sdiff_subset (half_pos hε)).trans_lt ?_
  exact (add_lt_add_right he (ε/2)).trans_eq (add_halves ε)

theorem Upper.first_limit (h : Upper) :
    Tendsto (fun N ↦ firstMass N (Icc 0 1)) atTop (𝓝 0) := by
  obtain ⟨b⟩ := h.localization
  have he := b.first_arcs.add h.first_rest
  rw [add_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hn
  have ht := integral_inter_add_sdiff (measurable_arcs N) (first_integrable N)
  rw [inter_eq_right.mpr (arcs_unit hn)] at ht
  rw [firstMass, firstMass, firstMass, rest, ← add_div, ht]

theorem Upper.mertens_limit (h : Upper) :
    Tendsto (fun N : ℕ ↦ |mertens (N : ℝ)| / (N : ℝ)^(3/4 : ℝ)) atTop (𝓝 0) := by
  have ht := h.first_limit.const_mul (2 * Real.pi)
  rw [mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ ht
  filter_upwards [eventually_ge_atTop 1] with N hn
  exact first_fourier hn

theorem mertens_limit_of_total (h : Tendsto totalMass atTop (𝓝 C₄)) :
    Tendsto (fun N : ℕ ↦ |mertens (N : ℝ)| / (N : ℝ)^(3/4 : ℝ)) atTop (𝓝 0) :=
  (upper_iff_total.mpr h).mertens_limit

end FareyFourthMoment
