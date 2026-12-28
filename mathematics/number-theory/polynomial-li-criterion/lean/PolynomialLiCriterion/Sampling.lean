-- SPDX-License-Identifier: CC-BY-4.0
module

public import PolynomialLiCriterion.Frequency
public import PolynomialLiCriterion.Dominant
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Tactic

/-!
# Sampling a dominant sum

Only two properties of the index sequence enter the transfer. It grows to
infinity and returns all finite phase vectors to the identity with bounded gaps.
-/

public section
noncomputable section
namespace PolynomialLi
open Filter Topology Polynomial
universe u

/-- An index of zero is a placeholder for a nonpositive polynomial value.
All sign and frequency tests below explicitly exclude such values. -/
@[expose] def index (P : ℤ[X]) (k : ℕ) : ℕ := (P.eval (k : ℤ)).toNat

theorem index_pos_iff (P : ℤ[X]) (k : ℕ) : 0 < index P k ↔ 0 < P.eval (k : ℤ) := by
  unfold index
  omega

theorem index_square : index (X^2) = fun k ↦ k^2 := by
  ext k
  simp only [index, eval_pow, eval_X, ← Nat.cast_pow, Int.toNat_natCast]

theorem index_tendsto {P : ℤ[X]} (hd : 0 < P.natDegree) (hl : 0 < P.leadingCoeff) :
    Tendsto (index P) atTop atTop := by
  let f := Int.castRingHom ℝ
  have hf : Function.Injective f := Int.cast_injective
  have hp : Tendsto (P.map f).eval atTop atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg
      (natDegree_pos_iff_degree_pos.1 (by rwa [natDegree_map_eq_of_injective hf]))
      (by rw [leadingCoeff_map_of_injective hf]; change (0 : ℝ) ≤ (P.leadingCoeff : ℝ)
          exact_mod_cast hl.le)
  have hcast : Tendsto (fun k : ℕ ↦ f (k : ℤ)) atTop atTop :=
    tendsto_intCast_atTop_atTop.comp tendsto_natCast_atTop_atTop
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [(hp.comp hcast).eventually (eventually_ge_atTop (b : ℝ))] with k hk
  change (b : ℝ) ≤ (P.map f).eval (f (k : ℤ)) at hk
  rw [eval_map_apply] at hk
  have h : (b : ℤ) ≤ P.eval (k : ℤ) := by
    change (b : ℝ) ≤ ((P.eval (k : ℤ) : ℤ) : ℝ) at hk
    exact_mod_cast hk
  unfold index
  omega

/-- A sampling sequence with bounded gaps between joint phase returns. -/
structure Sampling (a : ℕ → ℕ) : Prop where
  grows : Tendsto a atTop atTop
  returns : ∀ {α : Type u} [Fintype α] (z : α → ℂ), (∀ i, ‖z i‖ = 1) →
    ∀ U ∈ 𝓝 (1 : α → ℂ), BoundedGaps fun k ↦ (fun i ↦ z i ^ a k) ∈ U

/-- Polynomial indices with zero constant term meet both requirements. -/
theorem sampling_polynomial {P : ℤ[X]} (hd : 0 < P.natDegree) (hl : 0 < P.leadingCoeff)
    (h0 : P.eval 0 = 0) : Sampling.{u} (index P) := by
  have ht := index_tendsto hd hl
  refine ⟨ht, ?_⟩
  intro α _ z hz U hU
  refine (simultaneous_returns z hz P h0 hU).mono_eventually ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with k hk
  have he : (index P k : ℤ) = P.eval (k : ℤ) :=
    Int.toNat_of_nonneg ((index_pos_iff P k).mp hk).le
  simpa only [← he, zpow_natCast] using (fun h : (fun i ↦ z i ^ P.eval (k : ℤ)) ∈ U ↦ h)

theorem sampling_square : Sampling.{u} (fun k ↦ k^2) := by
  rw [← index_square]
  exact sampling_polynomial (by simp) (by simp) (by simp)

/-- The criterion ignores the finitely many nonpositive polynomial values. -/
@[expose] def Test (f : ℕ → ℝ) (a : ℕ → ℕ) : Prop :=
  ∀ᶠ k in atTop, 0 < a k → 0 ≤ f (a k)

/-- A strict exponential failure at a positive sampling parameter and index. -/
@[expose] def Bad (f : ℕ → ℝ) (a : ℕ → ℕ) (M c : ℝ) (k : ℕ) : Prop :=
  0 < k ∧ 0 < a k ∧ f (a k) < -c * M ^ (a k)

variable {ι : Type u} {w : ι → ℂ} {M : ℝ} {F : Finset ι} {a : ℕ → ℕ}

theorem Dominant.signal_returns (h : Dominant w M F) (ha : Sampling.{u} a)
    {b : ℝ} (hb : b < F.card) : BoundedGaps (fun k ↦ b < signal w M F (a k)) := by
  let g (x : F → ℂ) := ∑ i, (x i).re
  have hc : Continuous g := by unfold g; fun_prop
  have htop : b < g 1 := by simpa [g] using hb
  have hU : {x | b < g x} ∈ 𝓝 1 := hc.continuousAt.eventually (lt_mem_nhds htop)
  have hr := ha.returns (fun i : F ↦ w i.val / (M : ℂ))
    (fun i ↦ h.unit i i.property) _ hU
  refine hr.mono_eventually (Eventually.of_forall fun k hk ↦ ?_)
  unfold signal
  rw [← Finset.sum_coe_sort F]
  exact hk

/-- Every threshold strictly below the full multiplicity occurs with bounded gaps. -/
theorem Dominant.bad_gaps (h : Dominant w M F) (hw : Admissible w)
    (ha : Sampling.{u} a) {c : ℝ} (hc : c < F.card) : BoundedGaps (Bad (coeff w) a M c) := by
  obtain ⟨b,hcb,hb⟩ := exists_between hc
  refine (h.signal_returns ha hb).mono_eventually ?_
  have he := (h.normalized hw).comp ha.grows
  filter_upwards [eventually_gt_atTop 0,ha.grows.eventually (eventually_gt_atTop 0),
    he.eventually_const_lt (sub_neg.2 hcb)] with k hk hp herr
  intro hs
  refine ⟨hk,hp,?_⟩
  change c - b < -coeff w (a k) / M^(a k) - signal w M F (a k) at herr
  have hu : c < -coeff w (a k) / M^(a k) := by linarith
  have hmul := (lt_div_iff₀ (pow_pos h.pos _)).mp hu
  linarith

theorem Dominant.bad_density (h : Dominant w M F) (hw : Admissible w)
    (ha : Sampling.{u} a) {c : ℝ} (hc : c < F.card) :
    0 < lowerDensity (Bad (coeff w) a M c) :=
  (h.bad_gaps hw ha hc).positive

theorem Dominant.half_lt (h : Dominant w M F) : (1:ℝ)/2 < F.card := by
  have he : (1:ℝ) ≤ F.card := by exact_mod_cast h.nonempty.card_pos
  linarith

theorem Dominant.not_test (h : Dominant w M F) (hw : Admissible w)
    (ha : Sampling.{u} a) : ¬ Test (coeff w) a := by
  intro ht
  obtain ⟨k,⟨_,hk,hbad⟩,hgood⟩ :=
    ((h.bad_gaps hw ha h.half_lt).frequently.and_eventually ht).exists
  have := hgood hk
  linarith [pow_pos h.pos (a k)]

/-- A one-sided test for a general family, before imposing reflection symmetry. -/
theorem Admissible.test_iff (hw : Admissible w) (ha : Sampling.{u} a) :
    Test (coeff w) a ↔ ∀ i, ‖w i‖ ≤ 1 := by
  constructor
  · intro ht
    by_contra! h
    obtain ⟨M,F,hF⟩ := hw.exists_dominant h
    exact hF.not_test hw ha ht
  · intro h
    refine Eventually.of_forall fun k _ ↦ tsum_nonneg fun i ↦ ?_
    rw [term, Complex.sub_re, Complex.one_re]
    refine sub_nonneg.mpr ((Complex.re_le_norm _).trans ?_)
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (h i)

end PolynomialLi
