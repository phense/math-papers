-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.CutoffPrice. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Contacts.CutoffScale

/-!
# A uniformly positive price for a unit of mean at a finite cutoff
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {ν μ η : Measure ℝ} {a b T L : ℝ}

structure Priced (ν : Measure ℝ) (T L : ℝ) : Prop where
  positive : 0 < T
  law : LawAt ν 1
  global : ∀ {μ : Measure ℝ} {a : ℝ}, LawAt μ a →
    shortCost ν T ≤ shortCost μ T + L*(a-1)

/-- Testing against the full optimum at mean 3(T + 2π)/T gives a unit drop. -/
theorem Priced.discount (h : Priced ν T L) : T ≤ (2*T+6*π)*L := by
  obtain ⟨η,hη,hh⟩ := drop h.law h.positive
  have he : 1 ≤ L * (3*(T+2*π)/T - 1) := by linarith only [hh,h.global hη]
  have ht := h.positive
  convert mul_le_mul_of_nonneg_right he ht.le using 1
  · ring
  field_simp
  ring

theorem Priced.price_pos (h : Priced ν T L) : 0 < L :=
  pos_of_mul_pos_right (h.positive.trans_le h.discount)
    (by have := h.positive; positivity)

theorem Priced.floor (h : Priced ν T L) : min 1 T / 21 ≤ L := by
  rcases le_total T 1 with ht|ht
  · rw [min_eq_right ht]
    have hb : 2*T+6*π ≤ 21 := by linarith only [ht,pi_lt_d2]
    linarith only [h.discount,mul_le_mul_of_nonneg_right hb h.price_pos.le]
  rw [min_eq_left ht]
  have hb : 2*T+6*π ≤ 21*T := by linarith only [ht,pi_lt_d2]
  apply le_of_mul_le_mul_left _ h.positive
  linarith only [h.discount,mul_le_mul_of_nonneg_right hb h.price_pos.le]

theorem Priced.large_floor (h : Priced ν T L) (ht : 4 ≤ T) : 1/7 ≤ L := by
  have hb : 2*T+6*π ≤ 7*T := by linarith only [ht,pi_lt_d2]
  apply le_of_mul_le_mul_left _ h.positive
  linarith only [h.discount,mul_le_mul_of_nonneg_right hb h.price_pos.le]

theorem Priced.solves (h : Priced ν T L) : Solves ν 1 T :=
  ⟨h.law,fun hm ↦ by simpa using h.global hm⟩

def rightSlopes (ν : Measure ℝ) (T : ℝ) :=
  {z : ℝ | ∃ (η : Measure ℝ) (b : ℝ), LawAt η b ∧ 1 < b ∧
    z = (shortCost ν T-shortCost η T)/(b-1)}

theorem Solves.left_bound (hn : Solves ν 1 T) (hm : LawAt μ a) (ha : a < 1) :
    (shortCost μ T-shortCost ν T)/(1-a) ∈ upperBounds (rightSlopes ν T) := by
  rintro _ ⟨η,b,he,hb,rfl⟩
  have hh : 0 < b-a := sub_pos.mpr (ha.trans hb)
  have hw : (b-1)/(b-a) ∈ Icc (0:ℝ) 1 :=
    ⟨(div_pos (sub_pos.mpr hb) hh).le,(div_le_one hh).mpr (by linarith)⟩
  have hl := LogEnergy.weighted_law hm he hw
  rw [show (b-1)/(b-a)*a+(1-(b-1)/(b-a))*b = 1 by field_simp;ring] at hl
  have hu := (hn.least hl).trans (convex_cost hm he hw T)
  rw [div_le_div_iff₀ (sub_pos.mpr hb) (sub_pos.mpr ha)]
  field_simp at hu
  linarith only [hu]

theorem Solves.priced (hn : Solves ν 1 T) (ht : 0 < T) :
    ∃ L, Priced ν T L := by
  have he : (rightSlopes ν T).Nonempty :=
    ⟨_, Measure.dirac 2, 2, point_law (by norm_num), by norm_num, rfl⟩
  have hu : BddAbove (rightSlopes ν T) :=
    ⟨_,hn.left_bound (point_law le_rfl) one_pos⟩
  refine ⟨sSup (rightSlopes ν T),ht,hn.law,?_⟩
  intro μ a hm
  rcases lt_trichotomy a 1 with ha|rfl|ha
  · have hl := (le_div_iff₀ (sub_pos.mpr ha)).mp (csSup_le he (hn.left_bound hm ha))
    linarith only [hl]
  · simpa using hn.least hm
  have hl := (div_le_iff₀ (sub_pos.mpr ha)).mp (le_csSup hu (show
    (shortCost ν T-shortCost μ T)/(a-1) ∈ rightSlopes ν T from ⟨μ,a,hm,ha,rfl⟩))
  linarith only [hl]

end Cutoff

end MathPapers.FiniteBandFourierOptimization
