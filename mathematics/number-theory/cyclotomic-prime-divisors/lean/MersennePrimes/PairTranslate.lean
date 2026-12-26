module

public import MersennePrimes.ShiftSelberg
public import MersennePrimes.PairScale
import Mathlib.Tactic

/-! Uniform two-prime sieve in a translated interval. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem pair_denominator_bound {y : ℝ} (hy : 1 < y) {z : ℕ} (hz : 1 ≤ z)
    (hl : log y/8 ≤ log ((⌊√(z:ℝ)⌋₊:ℝ)+1)) {k : ℕ} (hk : 1 ≤ k)
    {r : ℤ} (hr : r ≠ 0) :
    y/(BoundingSieve.twoStep k r y z).selbergSum z ≤
      64 * (((2*k*r.natAbs:ℕ):ℝ)/(2*k*r.natAbs).totient)^2 * (y/(log y)^2) := by
  let s := BoundingSieve.twoStep k r y z
  let H := (((2*k*r.natAbs:ℕ):ℝ)/(2*k*r.natAbs).totient)^2
  have hp := zero_lt_one.trans hy
  have hh := log_pos hy
  have hpos := zero_lt_one.trans_le (s.one_le_selbergSum hz)
  have he : (log y/8)^2 ≤ H*s.selbergSum z := (pow_le_pow_left₀ (by positivity) hl 2).trans
    (BoundingSieve.log_sqrt_add_one_sq_le_totient_ratio_sq_mul_selbergSum_twoStep hk hr y z)
  rw [div_le_iff₀ hpos]
  calc
    _ = (64*y/(log y)^2)*(log y/8)^2 := by field_simp; norm_num
    _ ≤ (64*y/(log y)^2)*(H*s.selbergSum z) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by change _ = 64*H*(y/(log y)^2)*s.selbergSum z; ring

theorem translatedPair_bound :
    ∀ᶠ y : ℝ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ r : ℤ, r ≠ 0 → ∀ A : ℤ,
      let a : Fin 2 → ℤ := Fin.cons 1 (fun _ ↦ (k:ℤ))
      let b : Fin 2 → ℤ := Fin.cons 0 (fun _ ↦ r)
      (Int.linearFormsPrimeCount 2 a (translatedForms a b A) y:ℝ) ≤
        65 * (((2*k*r.natAbs:ℕ):ℝ)/(2*k*r.natAbs).totient)^2 * (y/(log y)^2) := by
  filter_upwards [pair_scale_error,eventually_gt_atTop 1] with y he hy k hk r hr A
  obtain ⟨z,hz,hz',hl⟩ := pair_square_level hy.le
  have hp := zero_lt_one.trans hy
  have hm := pair_denominator_bound hy hz hl hk hr
  have hs := translatedPair_upper hk r A hp.le hz
  have ht := he z hz hz'
  have hq : 0 < 2*k*r.natAbs :=
    Nat.mul_pos (Nat.mul_pos (by decide) hk) (Int.natAbs_pos.mpr hr)
  have hc : 1 ≤ (((2*k*r.natAbs:ℕ):ℝ)/(2*k*r.natAbs).totient)^2 := by
    refine one_le_pow₀ ((one_le_div (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq))).mpr ?_)
    exact Nat.cast_le.mpr (Nat.totient_le _)
  have hu := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ y/(log y)^2)
  exact hs.trans (by linarith)

end MersennePrimes
