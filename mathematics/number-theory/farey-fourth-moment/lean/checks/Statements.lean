-- SPDX-License-Identifier: CC-BY-4.0
import FareyFourthMoment.Core
import Mathlib.Tactic

/-!
Match the expanded formulas in the manuscript. This file imports only the
proofs with explicit hypotheses. It is not a dependency of any proof.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.sorry true
set_option warningAsError true

open FareyFourthMoment MeasureTheory Filter Set Topology

#check minor_sup_of_rh
#check joint_error_of_rh
#check interval_limit_of_rh
#check circle_limit_of_rh
#check weak_interval_of_rh
#check weak_circle_of_rh
#check total_limit_of_rh
#check moving_half_of_bounded
#check missed_cutoff_of_rh
#check weak_rate_of_rh
#check profile_error
#check rational_profile_right
#check rational_profile_left
#check profile_and_tail_of_rh
#check relative_rate_of_rh
#check paired_rate_of_rh
#check paired_circle_rate_of_rh
#check paired_total_rate_of_rh
#check cancellation_of_power
#check upper_iff_circle
#check mertens_limit_of_total
#check fourth_jump_formula
#check variation_of_rh
#check Prefix.estimate_of_rh
#check Prefix.center_of_rh
#check root_profile_of_rh
#check root_variation_of_rh
#check measurable_rate_of_rh
#check integral_tail_of_rh
#check refined_relative_of_rh

noncomputable section
namespace StatementCheck

def count (N : ℕ) (x : ℝ) :=
  (Rat.fareyCount N x : ℝ) - x * ∑ m ∈ Finset.Icc 1 N, (m.totient : ℝ)

def profile (t : ℝ) :=
  (∑ m ∈ Finset.Icc 1 ⌊t⌋₊, (m.totient : ℝ) * (1/(m : ℝ) - 1/t)) - 3/Real.pi^2*t

def integral : ℝ := ∫ t in Ioi (0 : ℝ), profile t^4

example (rh : RiemannHypothesis) {ε : ℝ} (he : 0 < ε) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ N : ℕ, 4 ≤ N → ∀ (a : ℕ → ℝ) (B : ℝ), 1 ≤ B →
      (∀ k ∈ Finset.Icc 1 N, |a k| ≤ 1) →
      (∀ m ≤ N, |∑ k ∈ Finset.Icc 1 m, a k| ≤ B) →
      |∑ k ∈ Finset.Icc 1 N, a k * PaperLib.ArithmeticFunction.mertens ((N/k:ℕ):ℝ)| ≤
        K * Real.sqrt B * (N:ℝ)^(1/2+ε) := by
  obtain ⟨K,hK,h⟩ := Prefix.estimate_of_rh rh he
  exact ⟨K,hK,fun N hn a B hb ha hs ↦ h hn (a := a) (B := B) ⟨hb,ha,hs⟩⟩

example (rh : RiemannHypothesis) {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → |profile t| ≤ C*t^(-p) :=
  root_profile_of_rh rh hp hp'

def layer (g : ℝ → ℝ) (q : ℕ) :=
  (∑ a ∈ (Finset.range q).filter (fun a ↦ Nat.Coprime a q), g ((a : ℝ)/q)) / (q : ℝ)^5

theorem count_eq (N : ℕ) : count N = Rat.fareyDiscrepancy N := by
  funext x
  rw [count,Rat.fareyDiscrepancy_def,Rat.fareyCount_one,Nat.cast_sum]

example (rh : RiemannHypothesis) :
    IntegrableOn (fun t ↦ profile t ^ 4) (Ioi 0) ∧ 0 < integral :=
  ⟨profile_integrable_of_rh rh,profile_pos_of_rh rh⟩

example (rh : RiemannHypothesis) (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 1)) (h : g 0 = g 1) :
    Tendsto (fun N : ℕ ↦ (∫ x in Icc (0 : ℝ) 1, g x * count N x ^ 4) / (N : ℝ)^3)
      atTop (𝓝 (2 * integral * ∑' j : ℕ, layer g (j+1))) := by
  have he := circle_limit_of_rh rh hg h
  have hs : (∑' q, atom g q) = ∑' j : ℕ, layer g (j+1) := by
    rw [← (atom_summable hg).sum_add_tsum_nat_add 1, Finset.sum_range_one,
      show atom g 0 = 0 by simp [atom], zero_add]
    rfl
  rw [hs] at he
  simp only [count_eq]
  exact he

example (rh : RiemannHypothesis) (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun N : ℕ ↦ (∫ x in Icc (0 : ℝ) 1, g x * count N x ^ 4) / (N : ℝ)^3)
      atTop (𝓝 (integral * (g 0 + g 1) + 2 * integral * ∑' j : ℕ, layer g (j+2))) := by
  simp only [count_eq]
  exact interval_limit_of_rh rh hg

example (rh : RiemannHypothesis) :
    Tendsto (fun N : ℕ ↦ (∫ x in Icc (0 : ℝ) 1, count N x ^ 4) / (N : ℝ)^3)
      atTop (𝓝 (2 * integral * (riemannZeta 4 / riemannZeta 5).re)) := by
  simp only [count_eq]
  exact total_limit_of_rh rh

example (rh : RiemannHypothesis) {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ S : ℝ, 1 ≤ S → 4*S^2 ≤ (N:ℝ) → (N:ℝ) ≤ 8*S^2 →
      (N : ℝ) * (∫ x in Icc (0 : ℝ) 1, |(count N x / N)^4 - spread N S x|) +
        (C₄ - (N : ℝ) * ∫ x in Icc (0 : ℝ) 1, spread N S x) ≤ C * (N : ℝ)^(-p) := by
  obtain ⟨C,hC,h⟩ := root_variation_of_rh rh hp hp'
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with N hn
  intro S hs hl hu
  simp only [count_eq]
  exact hn S ⟨hs,hl,hu⟩

example (rh : RiemannHypothesis) {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ S : ℝ, Wide N S → ∀ E : Set ℝ,
      MeasurableSet E → E ⊆ Icc (0 : ℝ) 1 →
      |(∫ x in E, count N x ^ 4) / (N : ℝ)^3 - (N : ℝ) * ∫ x in E, spread N S x| ≤
        C * (N : ℝ)^(-p) := by
  obtain ⟨C,hC,h⟩ := measurable_rate_of_rh rh hp hp'
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with N hn
  intro S w E hm hs
  have he := hn S w (E.indicator (fun _ ↦ 1)) (measurable_const.indicator hm)
    (fun x _ ↦ by by_cases hx : x ∈ E <;> simp [hx])
  have hid (f : ℝ → ℝ) :
      (∫ x in Icc (0 : ℝ) 1, E.indicator (fun _ ↦ (1:ℝ)) x * f x) = ∫ x in E, f x := by
    have hh : (fun x ↦ E.indicator (fun _ ↦ (1:ℝ)) x * f x) = E.indicator f := by
      funext x
      by_cases hx : x ∈ E <;> simp [hx]
    rw [hh,setIntegral_indicator hm,inter_eq_right.mpr hs]
  rw [mass,hid (fun x ↦ Rat.fareyDiscrepancy N x ^ 4),hid (spread N S)] at he
  simp only [count_eq]
  exact he

end StatementCheck
