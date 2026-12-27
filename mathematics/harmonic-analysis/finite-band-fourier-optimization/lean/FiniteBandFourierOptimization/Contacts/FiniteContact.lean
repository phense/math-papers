-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.FiniteContact. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Contacts.InsertPoint

/-!
# Exact complementary slackness on a finite frequency band
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {ν μ : Measure ℝ} {a L T : ℝ}

def slack (ν : Measure ℝ) (T L x : ℝ) :=
  shortBill (polar ν T) T x + L*(x-1) - shortCost ν T

theorem Priced.accounts (hn : Priced ν T L) (hm : LawAt μ a) :
    Integrable (slack ν T L) μ ∧ IntegrableOn (loss (polar ν T) μ) (Ioc 0 T) ∧
    (∫ x, slack ν T L x ∂μ) + (∫ t in Ioc 0 T, loss (polar ν T) μ t) =
      shortCost μ T + L*(a-1) - shortCost ν T := by
  have := hm.1
  have hq := polar_screen hn.law hn.positive le_rfl
  have hi := (hq.band_weak hm).1
  have hj : Integrable (fun x ↦ x - 1) μ := hm.2.2.1.sub (integrable_const _)
  have hk := hj.const_mul L
  obtain ⟨hl,he⟩ := hq.band_account hm
  refine ⟨(hi.add hk).sub (integrable_const _),hl,?_⟩
  unfold slack
  erw [he,integral_sub (hi.add hk) (integrable_const _),integral_add hi hk,
    integral_const_mul,integral_sub (show Integrable (fun x ↦ x) μ from hm.2.2.1)
      (integrable_const _),hm.2.2.2,integral_const,integral_const,probReal_univ,
    one_smul,one_smul]
  ring

theorem Priced.slack_nonnegative (hn : Priced ν T L) (hm : LawAt μ a) :
    0 ≤ᵐ[μ] slack ν T L :=
  hm.2.1.mono fun _ hx ↦ sub_nonneg.mpr (hn.minorant hx)

theorem Priced.loss_nonnegative (hn : Priced ν T L) (μ : Measure ℝ) :
    0 ≤ᵐ[volume.restrict (Ioc 0 T)] loss (polar ν T) μ :=
  (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦
    (polar_screen hn.law hn.positive le_rfl).loss_nonneg μ ht.1

theorem Priced.optimal_iff (hn : Priced ν T L) (hm : LawAt μ 1) :
    Solves μ 1 T ↔ (∀ᵐ x ∂μ, slack ν T L x = 0) ∧
      (∀ᵐ t ∂volume.restrict (Ioc 0 T), polar ν T t * charFun μ t = (‖charFun μ t‖:ℂ)) := by
  obtain ⟨hi,hj,he⟩ := hn.accounts hm
  have hl := hn.slack_nonnegative hm
  have hh := hn.loss_nonnegative μ
  rw [sub_self,mul_zero,add_zero] at he
  constructor
  · intro h
    have hu := h.least hn.law
    have hx := integral_nonneg_of_ae hl
    have hy := integral_nonneg_of_ae hh
    have h0 := (integral_eq_zero_iff_of_nonneg_ae hl hi).mp
      (show (∫ x, slack ν T L x ∂μ) = 0 by linarith only [hu,hx,hy,he])
    have h1 := (integral_eq_zero_iff_of_nonneg_ae hh hj).mp
      (show (∫ t in Ioc 0 T, loss (polar ν T) μ t) = 0 by linarith only [hu,hx,hy,he])
    refine ⟨h0,?_⟩
    filter_upwards [h1,ae_restrict_mem measurableSet_Ioc] with t ht ht'
    rw [loss,Pi.zero_apply] at ht
    have hz := (div_eq_zero_iff.mp ht).resolve_right ht'.1.ne'
    have hq := square_distance ‖charFun μ t‖ (polar ν T t * charFun μ t)
    rw [norm_mul,polar_norm ν ht'.2,one_mul,hz,sub_self,mul_zero,add_zero] at hq
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hq))
  rintro ⟨h0,h1⟩
  have hx : slack ν T L =ᵐ[μ] 0 := h0
  have hy : loss (polar ν T) μ =ᵐ[volume.restrict (Ioc 0 T)] 0 := by
    filter_upwards [h1] with t ht
    simp [loss,ht]
  rw [integral_congr_ae hx,integral_congr_ae hy] at he
  simp only [Pi.zero_apply,integral_zero,add_zero] at he
  exact ⟨hm,fun hk ↦ (sub_eq_zero.mp he.symm).trans_le (hn.solves.least hk)⟩

theorem Priced.contact (hn : Priced ν T L) : ∀ᵐ x ∂ν, slack ν T L x = 0 :=
  ((hn.optimal_iff hn.law).mp hn.solves).1

end Cutoff

end MathPapers.FiniteBandFourierOptimization
