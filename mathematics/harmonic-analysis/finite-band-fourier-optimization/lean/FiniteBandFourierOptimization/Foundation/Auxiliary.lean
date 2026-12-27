-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.Auxiliary. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.Contact
public import TauCeti.Analysis.Convex.Uniform.Basic
public import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
public import Mathlib.Analysis.InnerProductSpace.Convex
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Attainment of the auxiliary minimum

We apply Milman–Pettis and weak compactness to the closed convex sublevel
sets. Indexing the family by all trial densities avoids the choice of a
minimizing sequence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

/-- A supporting hyperplane for the full, untruncated auxiliary integral. -/
theorem Window.supporting {p q : ℝ → ℝ} (hp : Window p) (hq : Window q) :
    2*π * (∫ x, potential p x * (q x - p x)) ≤ action q - action p := by
  have hv := hq.toBoth.sub hp.toBoth
  have hl (x : ℝ) (hx : x ≤ 0) : (q-p) x = 0 := by
    have hn : x ∉ Ioo (0 : ℝ) 1 := fun h ↦ hx.not_gt h.1
    simp [hq.off x hn, hp.off x hn]
  have hi := hp.pair hv hl
  simp only [Pi.sub_apply] at hi
  rw [← hi, action, action, ← integral_sub hq.energy_integrable hp.energy_integrable]
  refine integral_mono (hp.slope_integrable hv) (hq.energy_integrable.sub hp.energy_integrable)
    (fun t ↦ ?_)
  rw [hat_sub hq.l1 hp.l1]
  exact slope_le _ _

namespace Auxiliary

abbrev Space := Lp ℝ 2 (volume : Measure ℝ)

/-- A common direct method for the full action and for actions with
frequency weights. The supporting vectors may depend on the input. -/
structure Supported (F : (ℝ → ℝ) → ℝ) : Prop where
  control : ∃ c : ℝ, ∀ {p}, Window p → action p ≤ F p + c
  support : ∀ {p}, Window p → ∃ g, MemLp g 2 ∧
    ∀ {q}, Window q → 2*π * (∫ x, g x * (q x - p x)) ≤ F q - F p

def sublevel (F : (ℝ → ℝ) → ℝ) (a : ℝ) : Set Space :=
  {u | ∃ p : ℝ → ℝ, Window p ∧ (u : ℝ → ℝ) =ᵐ[volume] p ∧ F p ≤ a}

variable {F : (ℝ → ℝ) → ℝ}

theorem Supported.affine (h : Supported F) {p : ℝ → ℝ} (hp : Window p) :
    ∃ g, MemLp g 2 ∧ ∀ {q}, Window q →
      2*π * ((∫ x, g x * q x) - ∫ x, g x * p x) ≤ F q - F p := by
  obtain ⟨g,hg,hf⟩ := h.support hp
  refine ⟨g,hg,fun {q} hq ↦ ?_⟩
  have hi : Integrable (fun x ↦ g x * q x) := hg.integrable_mul hq.l2
  have hj : Integrable (fun x ↦ g x * p x) := hg.integrable_mul hp.l2
  simpa only [mul_sub,integral_sub hi hj] using hf hq

theorem Supported.convex (h : Supported F) {p q : ℝ → ℝ} {r : ℝ}
    (hp : Window p) (hq : Window q) (hr : r ∈ Icc (0 : ℝ) 1) :
    F (blend p q r) ≤ (1-r)*F p + r*F q := by
  obtain ⟨g,hg,hf⟩ := h.affine (hp.blend hq hr)
  have hi : Integrable (fun x ↦ g x * p x) := hg.integrable_mul hp.l2
  have hj : Integrable (fun x ↦ g x * q x) := hg.integrable_mul hq.l2
  have he : (∫ x, g x * blend p q r x) =
      (1-r)*(∫ x, g x * p x) + r*(∫ x, g x * q x) := by
    simp only [blend,mul_add,mul_left_comm (g _) (1-r),mul_left_comm (g _) r,
      integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul]
  have h₁ := hf hp
  have h₂ := hf hq
  rw [he] at h₁ h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hr.2),
    mul_le_mul_of_nonneg_left h₂ hr.1]

theorem convex_sublevel (h : Supported F) (a : ℝ) : Convex ℝ (sublevel F a) := by
  rintro u ⟨p,hp,hu,hpa⟩ v ⟨q,hq,hv,hqa⟩ b r hb hr hbr
  have hs : r ∈ Icc (0 : ℝ) 1 := ⟨hr, by linarith⟩
  refine ⟨blend p q r, hp.blend hq hs, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add (b • u) (r • v), Lp.coeFn_smul b u,
      Lp.coeFn_smul r v, hu, hv] with x hx h1 h2 h3 h4
    simp only [hx, Pi.add_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, blend,
      show 1-r=b by linarith]
  · have hh := h.convex hp hq hs
    nlinarith [mul_le_mul_of_nonneg_left hpa (sub_nonneg.mpr hs.2),
      mul_le_mul_of_nonneg_left hqa hr]

theorem bounded_sublevel (h : Supported F) (a : ℝ) : Bornology.IsBounded (sublevel F a) := by
  obtain ⟨c,hc⟩ := h.control
  rw [isBounded_iff_forall_norm_le]
  refine ⟨8*|a+c|/(2*π)+1, ?_⟩
  rintro u ⟨p,hp,hu,ha⟩
  have he : ‖u‖^2 = ∫ y, p y ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hu.mono fun y hy ↦ by simp only [Real.inner_apply, hy, sq])
  have hi : ‖u‖^2 ≤ 8*|a+c|/(2*π) := by
    rw [he, le_div_iff₀ (by positivity : 0 < 2*π)]
    linarith [hp.coercive, hc hp,le_abs_self (a+c)]
  nlinarith [sq_nonneg (‖u‖-1)]

private theorem test_limit {u : ℕ → Space} {v : Space} {p : ℕ → ℝ → ℝ} {q g : ℝ → ℝ}
    (ht : Tendsto u atTop (𝓝 v)) (hp : ∀ i, (u i : ℝ → ℝ) =ᵐ[volume] p i)
    (hq : (v : ℝ → ℝ) =ᵐ[volume] q) (hg : MemLp g 2) :
    Tendsto (fun i ↦ ∫ x, g x * p i x) atTop (𝓝 (∫ x, g x * q x)) := by
  have he (w : Space) (r : ℝ → ℝ) (hw : (w : ℝ → ℝ) =ᵐ[volume] r) :
      inner ℝ (hg.toLp _) w = ∫ x, g x * r x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw, hg.coeFn_toLp] with x hx hgx
    rw [Real.inner_apply, hx, hgx]
  have hi : Tendsto (fun i ↦ inner ℝ (hg.toLp _) (u i)) atTop (𝓝 (inner ℝ (hg.toLp _) v)) :=
    tendsto_const_nhds.inner ht
  simp only [he v q hq, fun i ↦ he (u i) (p i) (hp i)] at hi
  exact hi

private theorem density_limit {u : ℕ → Space} {v : Space} {p : ℕ → ℝ → ℝ}
    (ht : Tendsto u atTop (𝓝 v)) (hp : ∀ i, (u i : ℝ → ℝ) =ᵐ[volume] p i)
    (hw : ∀ i, Window (p i)) :
    ∃ q, Window q ∧ (v : ℝ → ℝ) =ᵐ[volume] q := by
  obtain ⟨φ, _, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  let q := (Ioo (0 : ℝ) 1).indicator (fun x ↦ max (v x) 0)
  have he : (v : ℝ → ℝ) =ᵐ[volume] q := by
    filter_upwards [hφ, ae_all_iff.mpr hp] with x hx h
    by_cases h' : x ∈ Ioo (0 : ℝ) 1
    · have hnn : 0 ≤ v x := ge_of_tendsto hx (Eventually.of_forall fun i ↦ by
        rw [h (φ i)]; exact (hw _).nn x)
      rw [show q x = _ from indicator_of_mem h' _, max_eq_left hnn]
    · have hzero : (fun i ↦ u (φ i) x) = fun _ ↦ (0 : ℝ) := by
        funext i; rw [h (φ i), (hw _).off x h']
      rw [hzero] at hx
      rw [show q x = 0 from indicator_of_notMem h' _]
      exact tendsto_nhds_unique hx tendsto_const_nhds
  have h2 : MemLp q 2 := (Lp.memLp v).ae_eq he
  have hflat (f : ℝ → ℝ) (hf : ∀ x, x ∉ Ioo (0 : ℝ) 1 → f x = 0) :
      flat * f = f := by
    funext x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · simp [flat, hx]
    · simp [hf x hx]
  have ho : ∀ x, x ∉ Ioo (0 : ℝ) 1 → q x = 0 := fun _ hx ↦ indicator_of_notMem hx _
  refine ⟨q, ⟨⟨?_, h2⟩, ?_, ho, ?_⟩, he⟩
  · have hi := flat_window.l2.integrable_mul h2
    rwa [hflat q ho] at hi
  · intro x; unfold q; exact indicator_nonneg (fun _ _ ↦ le_max_right _ _) x
  · have hh := test_limit ht hp he flat_window.l2
    change Tendsto (fun i ↦ ∫ x, (flat * p i) x) atTop (𝓝 (∫ x, (flat * q) x)) at hh
    simp only [fun i ↦ hflat (p i) (hw i).off, hflat q ho, fun i ↦ (hw i).mass] at hh
    exact tendsto_nhds_unique hh tendsto_const_nhds

theorem restricted_potential {p : ℝ → ℝ} (hp : Window p) :
    MemLp ((Ioo (0 : ℝ) 1).indicator (potential p)) 2 := by
  have hm : AEStronglyMeasurable (potential p) volume :=
    ((hp.l1.div_const 2).aestronglyMeasurable).add hp.rest_continuous.aestronglyMeasurable
  refine ((hp.l2.const_mul (1/2 : ℝ)).add (flat_window.l2.const_mul (level p))).of_le
    (hm.indicator measurableSet_Ioo) (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hx, Pi.add_apply, flat, indicator_of_mem hx]
    have hb := hp.majorant hx.1.le
    have hh := hp.square_ge_one
    rw [Real.norm_eq_abs, Real.norm_eq_abs, potential]
    apply le_trans (abs_add_le _ _) (le_trans _ (le_abs_self _))
    rw [abs_div, abs_of_nonneg (hp.nn x), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · rw [indicator_of_notMem hx, norm_zero]
    exact norm_nonneg _

theorem closed_sublevel (h : Supported F) (a : ℝ) : IsClosed (sublevel F a) := by
  apply isClosed_of_closure_subset
  intro v hv
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp hv
  choose p hp he ha using (show ∀ i, ∃ p : ℝ → ℝ, Window p ∧ (u i : ℝ → ℝ) =ᵐ[volume] p ∧
    F p ≤ a from hu)
  obtain ⟨q,hq,hv⟩ := density_limit ht he hp
  refine ⟨q,hq,hv,?_⟩
  obtain ⟨g,hg,hf⟩ := h.affine hq
  have hi := test_limit ht he hv hg
  have hlim := (hi.sub_const (∫ x, g x * q x)).const_mul (2*π)
  rw [sub_self, mul_zero] at hlim
  have hh : 0 ≤ a - F q := by
    refine le_of_tendsto hlim (Eventually.of_forall fun i ↦ ?_)
    exact (hf (hp i)).trans (sub_le_sub_right (ha i) _)
  exact sub_nonneg.mp hh

theorem compact_sublevel (h : Supported F) (a : ℝ) :
    IsCompact (toWeakSpace ℝ Space '' sublevel F a) :=
  TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
    (closed_sublevel h a) (convex_sublevel h a) (bounded_sublevel h a)

theorem Supported.minimize (hF : Supported F) :
    ∃ p, Window p ∧ ∀ q, Window q → F p ≤ F q := by
  let W := {p : ℝ → ℝ // Window p}
  have hw : Nonempty W := ⟨⟨flat, flat_window⟩⟩
  let S (w : W) := toWeakSpace ℝ Space '' sublevel F (F w.val)
  have hc (w : W) : IsCompact (S w) := compact_sublevel hF _
  have hn (w : W) : (S w).Nonempty :=
    ⟨_, w.property.l2.toLp _, ⟨w.val,w.property,w.property.l2.coeFn_toLp,le_rfl⟩, rfl⟩
  have hm (w v : W) (h : F w.val ≤ F v.val) : S w ⊆ S v := by
    apply image_mono
    rintro u ⟨p,hp,he,ha⟩
    exact ⟨p,hp,he,ha.trans h⟩
  have hd : Directed (· ⊇ ·) S := by
    intro w v
    rcases le_total (F w.val) (F v.val) with h | h
    · exact ⟨w, subset_rfl, hm w v h⟩
    · exact ⟨v, hm v w h, subset_rfl⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hd hn hc (fun w ↦ by
      unfold S
      rw [← closure_eq_iff_isClosed, ← (convex_sublevel hF _).toWeakSpace_closure ℝ,
        (closed_sublevel hF _).closure_eq])
  obtain ⟨u,⟨p,hp,he,_⟩,hu⟩ := mem_iInter.mp hx ⟨flat,flat_window⟩
  refine ⟨p,hp,fun q hq ↦ ?_⟩
  obtain ⟨v,⟨r,hrw,hf,hr⟩,hv⟩ := mem_iInter.mp hx ⟨q,hq⟩
  have huv : u = v := (toWeakSpace ℝ Space).injective (hu.trans hv.symm)
  subst v
  obtain ⟨g,_,hg⟩ := hF.support hp
  have hz : (∫ x, g x * (r x - p x)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [he,hf] with x hx hy
    simp [← hx,← hy]
  have hh := hg hrw
  rw [hz,mul_zero] at hh
  exact (sub_nonneg.mp hh).trans hr

theorem restrict_pair {H p q : ℝ → ℝ} (hp : Window p) (hq : Window q) :
    (∫ x, (Ioo (0 : ℝ) 1).indicator H x * (q x - p x)) =
      ∫ x, H x * (q x - p x) := by
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · simp only [indicator_of_mem hx]
  · simp [hp.off x hx,hq.off x hx]

theorem supported_action : Supported action := by
  refine ⟨⟨0,fun _ ↦ le_add_of_nonneg_right le_rfl⟩,fun {p} hp ↦
    ⟨_,restricted_potential hp,fun {q} hq ↦ ?_⟩⟩
  rw [restrict_pair hp hq]
  exact hp.supporting hq

end Auxiliary

theorem exists_best : ∃ p : ℝ → ℝ, Best p := Auxiliary.supported_action.minimize

end MathPapers.FiniteBandFourierOptimization
