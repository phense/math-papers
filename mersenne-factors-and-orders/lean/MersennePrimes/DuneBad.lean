module

public import MersennePrimes.DuneMass
import Mathlib.Tactic

/-! The common multiplier controls each prefix of the primes lost in the upper range. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

@[expose] def DuneInput (L : ℝ) : Prop :=
  ∀ᶠ x : ℝ in atTop, ∀ T : ℝ, 1 ≤ T →
    (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ ((mersenne p).minFac:ℝ) ≤ T*p)).card:ℝ) ≤
      L*(x/(log x)^2)*log T

@[expose] def duneBad (H B : ℕ) :=
  B.primesLE.filter (fun p ↦ H < p ∧ (mersenne p).minFac ≤ B)

@[expose] def duneLoss (H B : ℕ) := ∑ p ∈ duneBad H B, (1:ℝ)/p

theorem duneBad_cover {H B : ℕ} (ht : 0 < H) (k : ℕ) :
    (duneBad H B).filter (fun p ↦ p ≤ k) ⊆
      k.primesLE.filter (fun p ↦ ((mersenne p).minFac:ℝ) ≤ (B:ℝ)/H*p) := by
  intro p hp
  obtain ⟨hl,hu⟩ := mem_filter.mp hp
  obtain ⟨hm,ha,hb⟩ := mem_filter.mp hl
  refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hu,(Nat.mem_primesLE.mp hm).2⟩,
    (Nat.cast_le.mpr hb).trans ?_⟩
  exact le_trans (le_of_eq (div_mul_cancel₀ (B:ℝ) (by positivity : (H:ℝ) ≠ 0)).symm)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha.le) (by positivity))

theorem duneBad_bound {L : ℝ} (hl : 0 < L) (hi : DuneInput L) :
    ∀ᶠ H : ℕ in atTop, ∀ B : ℕ, H ≤ B → ∀ k ∈ Icc H B,
      (((duneBad H B).filter (fun p ↦ p ≤ k)).card:ℝ) ≤
        (L*log ((B:ℝ)/H)/(log H)^2)*k := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop (R:=ℝ) |>.eventually hi)
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop K] with H ht he B hb k hk
  have ha := (mem_Icc.mp hk).1
  have hp : (1:ℝ) < H := by exact_mod_cast ht
  have hx : (1:ℝ) ≤ (B:ℝ)/H :=
    (one_le_div (by linarith)).mpr (Nat.cast_le.mpr hb)
  have hc := hK k (he.trans ha) _ hx
  rw [Nat.floor_natCast] at hc
  refine (Nat.cast_le.mpr (card_le_card (duneBad_cover (by omega) k))).trans (hc.trans ?_)
  rw [show L*log ((B:ℝ)/H)/(log H)^2*k = L*(k/(log H)^2)*log ((B:ℝ)/H) by ring]
  have hh := log_pos hp
  have hu := log_le_log (by linarith : 0 < (H:ℝ)) (Nat.cast_le.mpr ha)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)) hl.le)
      (log_nonneg hx)

end MersennePrimes
