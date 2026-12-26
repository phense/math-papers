module

public import MersennePrimes.JointAllShare
import Mathlib.Tactic

/-! Full relative prime density for any exponent-dependent cutoff of size at most p to the power 1 + o(1). -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem jointPi_atTop : Tendsto (fun x : ℝ ↦ (⌊x⌋₊.primeCounting:ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp (Nat.tendsto_primeCounting.comp tendsto_nat_floor_atTop)

theorem jointBad_limit (hw : WeightedUpper) (hi : SiftEstimate)
    (hh : PrimeHarmonicEstimate) (hd : JointDensity) (ht : JointMean)
    {g : ℕ → ℝ} (hg : ∀ e : ℝ, 0 < e → ∀ᶠ p : ℕ in atTop, g p ≤ (p:ℝ)^(1+e)) :
    Tendsto (fun x : ℝ ↦
      (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ ((mersenne p).minFac:ℝ) ≤ g p)).card:ℝ) /
        ⌊x⌋₊.primeCounting) atTop (𝓝 0) := by
  obtain ⟨B,hB,h⟩ := jointBad_all hw hi hh hd ht
  refine tendsto_order.mpr ⟨fun a ha ↦ Eventually.of_forall fun x ↦ ha.trans_le
    (by positivity),?_⟩
  intro δ hδ
  let e := δ/2/B
  have he : 0 < e := by unfold e; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hg e he)
  filter_upwards [eventually_ge_atTop 2,jointPi_atTop.eventually
    (eventually_gt_atTop ((N:ℝ)/(δ/2)))] with x hx hp
  have hp₀ : (0:ℝ) < ⌊x⌋₊.primeCounting := lt_of_le_of_lt (by positivity) hp
  let T := Nat.primesLE ⌊x⌋₊
  let S := T.filter (fun p ↦ ((mersenne p).minFac:ℝ) ≤ g p)
  let U := T.filter (fun p ↦ ((mersenne p).minFac:ℝ) ≤ (p:ℝ)^(1+e))
  have hs : S ⊆ range N ∪ U := by
    intro p hq
    obtain ⟨hp',hu⟩ := mem_filter.mp hq
    rcases lt_or_ge p N with h₁ | h₁
    · exact mem_union_left _ (mem_range.mpr h₁)
    exact mem_union_right _ (mem_filter.mpr ⟨hp',hu.trans (hN p h₁)⟩)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  rw [card_range] at hc
  change (S.card:ℝ) / ⌊x⌋₊.primeCounting < δ
  rw [div_lt_iff₀ hp₀]
  refine lt_of_le_of_lt (by exact_mod_cast hc : (S.card:ℝ) ≤ N+(U.card:ℝ)) ?_
  have hu : (U.card:ℝ) ≤ δ/2*⌊x⌋₊.primeCounting := by
    have hu := h x hx e he.le
    rw [show B*e = δ/2 by unfold e; field_simp] at hu
    exact hu
  rw [div_lt_iff₀ (by positivity)] at hp
  linarith

theorem jointGood_limit (hw : WeightedUpper) (hi : SiftEstimate)
    (hh : PrimeHarmonicEstimate) (hd : JointDensity) (ht : JointMean)
    {g : ℕ → ℝ} (hg : ∀ e : ℝ, 0 < e → ∀ᶠ p : ℕ in atTop, g p ≤ (p:ℝ)^(1+e)) :
    Tendsto (fun x : ℝ ↦
      (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ g p < ((mersenne p).minFac:ℝ))).card:ℝ) /
        ⌊x⌋₊.primeCounting) atTop (𝓝 1) := by
  have he := (jointBad_limit hw hi hh hd ht hg).const_sub 1
  rw [sub_zero] at he
  refine he.congr' ?_
  filter_upwards [jointPi_atTop.eventually (eventually_gt_atTop 0)] with x hx
  have hc := card_filter_add_card_filter_not (s := Nat.primesLE ⌊x⌋₊)
    (fun p ↦ ((mersenne p).minFac:ℝ) ≤ g p)
  rw [Nat.primesLE_card_eq_primeCounting] at hc
  simp only [not_le] at hc
  have hh' := congrArg (fun n : ℕ ↦ (n:ℝ)) hc
  simp only [Nat.cast_add] at hh'
  field_simp
  linarith

end MersennePrimes
