module

public import MersennePrimes.TidalMass
import Mathlib.Tactic

/-! An explicit error for the full harmonic mass on a moving interval. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

@[expose] def TidalInput (C : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → |(∑ p ∈ n.primesLE, log p/(p:ℝ)) - log n| ≤ C

@[expose] def tidalSpan (H B : ℕ) := log B - log H

theorem tidalLog_bound {C : ℝ} (hc : TidalInput C) {H B : ℕ} (ht : 2 ≤ H) (hu : H ≤ B) :
    |tidalLog H B - tidalSpan H B| ≤ 2*C := by
  have ha := hc H ht
  have hb := hc B (ht.trans hu)
  rw [tidalLog,tidalBand,sum_sdiff_eq_sub (Nat.primesLE_mono hu),tidalSpan]
  rw [abs_le] at ha hb ⊢
  constructor <;> linarith

theorem tidalLog_algebra {a t C w : ℝ} (ha : 0 < a) (ht : 0 < t) (hc : 0 < C)
    (hl : t-2*C ≤ (a+t)*w) (hu : a*w ≤ t+2*C) :
    |a*w/t-1| ≤ 2*C/t+t/a := by
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ ht]
    have hx : (1-(2*C/t+t/a))*t*(a+t) ≤ (t-2*C)*a := by
      field_simp
      nlinarith [mul_pos (sq_pos_of_pos ht) ha,mul_pos hc ht,
        mul_pos (mul_pos hc ht) ha,mul_pos (sq_pos_of_pos ht) ht]
    apply le_of_mul_le_mul_right _ (add_pos ha ht)
    linarith [mul_le_mul_of_nonneg_right hl ha.le]
  have hx : a*w/t ≤ 1+2*C/t := by
    rw [div_le_iff₀ ht,add_mul,one_mul,div_mul_cancel₀ _ ht.ne']
    exact hu
  linarith [div_pos ht ha]

theorem tidalMass_bound {C : ℝ} (hc : 0 < C) (hi : TidalInput C)
    {H B : ℕ} (ht : 2 ≤ H) (hu : H < B) :
    |log H*tidalMass H B/tidalSpan H B - 1| ≤
      2*C/tidalSpan H B + tidalSpan H B/log H := by
  have hh : (1:ℝ) < H := by exact_mod_cast ht
  have hl := log_pos hh
  have hp : 0 < tidalSpan H B :=
    sub_pos.mpr (log_lt_log (by linarith) (Nat.cast_lt.mpr hu))
  have he := abs_le.mp (tidalLog_bound hi ht hu.le)
  obtain ⟨h1,h2⟩ := tidalMass_compare (B:=B) (by omega : 0 < H)
  exact tidalLog_algebra hl hp hc (by rw [tidalSpan,add_sub_cancel]; unfold tidalSpan at he; linarith)
    (by linarith)

end MersennePrimes
