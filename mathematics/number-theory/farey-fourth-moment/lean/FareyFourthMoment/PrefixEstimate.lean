-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.PrefixPowers
import Mathlib.Tactic

/-!
# A uniform RH bound for the Mertens transform of a finite sequence
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment.Prefix
open MeasureTheory Set

/-- Both the coefficients and the prefix bound may depend on the order.
There are no restrictions on the sequence after its last term. -/
theorem estimate_of_rh (rh : RiemannHypothesis) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {N : ℕ}, 4 ≤ N → ∀ {a : ℕ → ℝ} {B : ℝ}, Bound a N B →
      |testSum a N| ≤ K * Real.sqrt B * (N:ℝ)^(1/2+ε) := by
  let η := min (ε/2) (1/4)
  have he0 : 0 < η := lt_min (by positivity) (by norm_num)
  have he1 : η ≤ 1/4 := min_le_right _ _
  have he2 : η ≤ ε/2 := min_le_left _ _
  let σ : ℝ := 1/2 + η/2
  let δ : ℝ := η/4
  have hs : 1/2 < σ := by unfold σ; linarith
  have hs' : σ ≤ 1 := by unfold σ; linarith
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1 := by unfold δ; linarith
  obtain ⟨C,hC,hzeta⟩ :=
    ArithmeticFunction.exists_inv_riemannZeta_bound_of_riemannHypothesis rh he0 he1
  obtain ⟨P,hP,hper⟩ := perron
  let W := weightedConst σ δ
  have hW : 0 < W := weightedConst_pos σ hd
  let K := 6*C*W+24*C+P
  have hK : 0 < K := by unfold K; positivity
  refine ⟨max 1 (K*2^(1/2+ε)),le_max_left _ _,?_⟩
  intro N hn a B b
  let y := (N:ℝ)+1/2
  let c := 1+1/Real.log y
  let T := y^3
  have hn' : 4 ≤ (N:ℝ) := by exact_mod_cast hn
  have hy : 4 ≤ y := by unfold y; linarith
  have hp : 0 < y := by linarith
  have hy1 : 1 ≤ y := by linarith
  have hny : (N:ℝ) ≤ y := by unfold y; linarith
  have hyt : y ≤ 2*N := by unfold y; linarith
  obtain ⟨hc,hc',hyc⟩ := right_edge hy (c := c) rfl
  have ht : 2 ≤ T := by
    have := pow_le_pow_left₀ (by norm_num) hy 3
    unfold T
    linarith
  have w : Box σ c T := ⟨hs,hs',hc,hc',ht,
    fun z hu hu' ↦ (hzeta z hu (hu'.trans hc')).1⟩
  let Z := 2*C*T^δ
  have ht0 := w.pos
  have hZ : 0 < Z := by unfold Z; positivity
  have hz : ∀ z ∈ rect σ c T, ‖reciprocal z‖ ≤ Z :=
    w.reciprocal_uniform hC.le hd hd' fun z h h' ↦ (hzeta z h h').2
  let J := normalized (integrand a N y) c T
  have hJ : ‖J - (testSum a N : ℂ)‖ ≤ P :=
    (hper (y := y) w b (by omega) rfl rfl).trans (truncation_le hny hy1 hP.le)
  have hleft := b.cost_le hs hs' (by linarith : 1 ≤ T) hd
  have hright : 4*((N:ℝ)*Z*y^c/T) ≤ 12*Z := horizontal_le hny hy1 hyc hZ.le
  calc
    |testSum a N| = ‖(testSum a N : ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs]
    _ ≤ ‖J‖ + ‖J - (testSum a N : ℂ)‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le J (J - (testSum a N : ℂ))
    _ ≤ 3*Z*y^σ*cost a N σ T + 4*((N:ℝ)*Z*y^c/T) + P :=
      add_le_add (w.contour hy1 hZ.le hz b) hJ
    _ ≤ 3*Z*y^σ*(W*Real.sqrt B*T^δ) + 12*Z + P :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hleft (by positivity)) hright) le_rfl
    _ ≤ K*Real.sqrt B*y^(σ+6*δ) :=
      powers_le hy1 (by linarith : 0 ≤ σ) hd b.ge hC.le hP.le
    _ ≤ K*Real.sqrt B*(2*N:ℝ)^(1/2+ε) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (Real.rpow_le_rpow_of_exponent_le hy1
        (by unfold σ δ; linarith : σ+6*δ ≤ 1/2+ε)).trans
        (Real.rpow_le_rpow hp.le hyt (by positivity))
    _ = K*2^(1/2+ε)*Real.sqrt B*(N:ℝ)^(1/2+ε) := by
      rw [Real.mul_rpow zero_le_two (Nat.cast_nonneg N)]
      ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

end FareyFourthMoment.Prefix
