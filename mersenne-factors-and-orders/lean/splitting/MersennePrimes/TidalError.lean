module

public import MersennePrimes.TidalLog
import Mathlib.Tactic

/-! A normalized error bound for the harmonic mass of actual survivors. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

theorem tidalLoss_bound {L : ℝ} (hl : 0 < L) (hi : DuneInput L) :
    ∀ᶠ H : ℕ in atTop, ∀ B : ℕ, H < B →
      log H*duneLoss H B/tidalSpan H B ≤ L*(1/log H+tidalSpan H B/log H) := by
  filter_upwards [duneBound hl hi,eventually_ge_atTop 2] with H he ht B hb
  have hh : (1:ℝ) < H := by exact_mod_cast ht
  have hx := log_pos hh
  have hg : (0:ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hy : 0 < tidalSpan H B := sub_pos.mpr (log_lt_log (by linarith) (Nat.cast_lt.mpr hb))
  have hk := he B hb.le
  rw [log_div hg.ne' (by linarith : (H:ℝ) ≠ 0)] at hk
  change duneLoss H B ≤ L*tidalSpan H B*(1+tidalSpan H B)/(log H)^2 at hk
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hk hx.le) hy.le).trans ?_
  exact le_of_eq (by field_simp)

theorem tidalError {L C : ℝ} (hl : 0 < L) (hi : DuneInput L)
    (hc : 0 < C) (hm : TidalInput C) :
    ∀ᶠ H : ℕ in atTop, ∀ B : ℕ, H < B →
      |log H*tidalGood H B/tidalSpan H B - 1| ≤
        2*C/tidalSpan H B + tidalSpan H B/log H + L*(1/log H + tidalSpan H B/log H) := by
  filter_upwards [tidalLoss_bound hl hi,eventually_ge_atTop 2] with H he ht B hb
  have hh : (1:ℝ) < H := by exact_mod_cast ht
  have hx := log_pos hh
  have hy : 0 < tidalSpan H B := sub_pos.mpr (log_lt_log (by linarith) (Nat.cast_lt.mpr hb))
  have hc' : 0 ≤ duneLoss H B := sum_nonneg fun _ _ ↦ by positivity
  have hp : 0 ≤ log H*duneLoss H B/tidalSpan H B := by positivity
  have ha := tidalMass_bound hc hm ht hb
  rw [tidalMass_split,mul_add,add_div,abs_le] at ha
  rw [abs_le]
  constructor <;> linarith [he B hb]

end MersennePrimes
