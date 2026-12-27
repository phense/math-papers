-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.InitialAtom. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Contacts.AverageGradient

/-!
# The mass at the origin is positive and is shared by all minimizing laws
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {ν μ : Measure ℝ} {T L : ℝ}

theorem Priced.initial_mass (hn : Priced ν T L) (hm : Solves μ 1 T) :
    μ.real {0} * (gradient (polar ν T) T 0 + L) = L := by
  have := hm.law.1
  obtain ⟨hi,he⟩ := hn.average_gradient hm
  let g := gradient (polar ν T) T
  have h : (fun x ↦ g x+L) =ᵐ[μ] ({0} : Set ℝ).indicator (fun _ ↦ g 0+L) := by
    filter_upwards [hm.law.2.1,((hn.optimal_iff hm.law).mp hm).1] with x hx hx'
    rcases hx.eq_or_lt with h|h
    · subst x
      simp
    rw [indicator_of_notMem (show x ∉ ({0} : Set ℝ) from h.ne')]
    exact hn.stationary h hx'
  have hu := integral_congr_ae h
  rw [integral_add hi (integrable_const L),he,integral_const,probReal_univ,one_smul,
    zero_add,integral_indicator_const _ (measurableSet_singleton _),smul_eq_mul] at hu
  exact hu.symm

theorem Priced.initial_floor (hn : Priced ν T L) (hm : Solves μ 1 T) :
    1/(1+21*max 1 T) ≤ μ.real {0} := by
  have ht := hn.positive
  have hp := hn.price_pos
  have hg := le_trans (le_abs_self _) (gradient_bound (polar_screen hn.law ht le_rfl) ht 0)
  have he : T ≤ 21 * max 1 T * L := by
    rcases le_total T 1 with h|h
    · rw [max_eq_left h]
      have h' := hn.floor
      rw [min_eq_right h] at h'
      linarith
    rw [max_eq_right h]
    have h' := hn.floor
    rw [min_eq_left h] at h'
    linarith only [mul_le_mul_of_nonneg_left h' ht.le]
  have hw := mul_le_mul_of_nonneg_left (hg.trans he) (measureReal_nonneg (μ:=μ) (s:={0}))
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hp
  linarith only [hw,hn.initial_mass hm]

theorem Priced.common_mass (hn : Priced ν T L) (hm : Solves μ 1 T) :
    μ.real {0} = ν.real {0} := by
  have he := hn.initial_mass hn.solves
  have hp : gradient (polar ν T) T 0 + L ≠ 0 :=
    right_ne_zero_of_mul (he.trans_ne hn.price_pos.ne')
  exact mul_right_cancel₀ hp ((hn.initial_mass hm).trans he.symm)

theorem Priced.origin (hn : Priced ν T L) : slack ν T L 0 = 0 := by
  have ht := hn.positive
  have hp := (show 0 < 1/(1+21*max 1 T) by positivity).trans_le (hn.initial_floor hn.solves)
  by_contra h
  have he : ν {0} = 0 := measure_eq_zero_iff_ae_notMem.mpr
    (hn.contact.mono fun _ hx hx' ↦ h ((mem_singleton_iff.mp hx') ▸ hx))
  simp [Measure.real_def,he] at hp

end Cutoff

end MathPapers.FiniteBandFourierOptimization
