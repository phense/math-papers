module

public import MersennePrimes.CovePrefix
import Mathlib.Tactic

/-! Strictly positive harmonic mass follows from a single fixed-power prime estimate. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

@[expose] def coveHarmonic (B : ℕ) :=
  ∑ p ∈ coveSurvivors B, (1:ℝ)/p

theorem coveLower_ceil {B : ℕ} (ht : 1 < B) {β : ℝ} (hb : 0 < β) (hu : β < 1) :
    0 < ⌈(B:ℝ)^β⌉₊ ∧ ⌈(B:ℝ)^β⌉₊ ≤ B ∧
      log ⌈(B:ℝ)^β⌉₊ ≤ log 2 + β*log B := by
  have hp : (1:ℝ) < B := by exact_mod_cast ht
  have ha := one_le_rpow hp.le hb.le
  have hx : (B:ℝ)^β ≤ B :=
    (rpow_le_rpow_of_exponent_le hp.le hu.le).trans_eq (rpow_one _)
  have he := Nat.ceil_pos.mpr (by positivity : 0 < (B:ℝ)^β)
  have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ (B:ℝ)^β)
  refine ⟨he,Nat.ceil_le.mpr hx,?_⟩
  have hy : (⌈(B:ℝ)^β⌉₊:ℝ) ≤ 2*(B:ℝ)^β := by linarith
  have hl := log_le_log (by positivity) hy
  rwa [log_mul (by norm_num) (by positivity),log_rpow (by positivity)] at hl

theorem coveLower {d β : ℝ} (hd : 1 < d) (hb : 1/d < β) (hu : β < 1) (hs : CoveShare d) :
    ∀ᶠ B : ℕ in atTop, (1-β)/64 ≤ coveHarmonic B := by
  have ht := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul_atTop
    (by linarith : 0 < 1-β)
  filter_upwards [eventually_gt_atTop 1,covePrefix_uniform hd hb hs,
    ht.eventually (eventually_ge_atTop (2*log 2))] with B h1 hc ht'
  change 2*log 2 ≤ (1-β)*log B at ht'
  have hl := log_pos (show (1:ℝ) < B by exact_mod_cast h1)
  have hh : 0 < β := lt_trans (by positivity : 0 < 1/d) hb
  obtain ⟨ha,hb',hy⟩ := coveLower_ceil h1 hh hu
  have he := coveMass ha hb' (S:=coveSurvivors B)
    (fun p h ↦ ⟨(coveSurvivors_mem.mp h).2.1.pos,(coveSurvivors_mem.mp h).1⟩)
    (by positivity : 0 < 16*log B) (fun k hk ↦ hc k
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr (mem_Ico.mp hk).1)) (mem_Ico.mp hk).2.le)
  rw [← mul_le_mul_iff_right₀ hl,coveHarmonic]
  linarith

end MersennePrimes
