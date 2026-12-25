module

public import MersennePrimes.CoveSurvivors
import Mathlib.Tactic

/-! A uniform count of survivors in prefixes above a power of the threshold. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

@[expose] def CoveShare (d : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, (k.primeCounting:ℝ) ≤ 2*(covePower d k).card

theorem covePrefix {k B : ℕ} (ht : 32 ≤ k) (hk : k ≤ B) {d : ℝ} (hd : 1 < d)
    (hs : (k.primeCounting:ℝ) ≤ 2*(covePower d k).card)
    (he : 16*log B*(B:ℝ)^(1/d) ≤ k) :
    (k:ℝ) ≤ 16*log B*(((coveSurvivors B).filter (fun p ↦ p ≤ k)).card:ℝ) := by
  have ht' : (32:ℝ) ≤ k := by exact_mod_cast ht
  have hl := log_pos (by linarith : 1 < (k:ℝ))
  have hu := log_le_log (by linarith : 0 < (k:ℝ)) (Nat.cast_le.mpr hk)
  have hh := jointPi_lower ht'
  rw [Nat.floor_natCast] at hh
  have hx := (div_le_iff₀ hl).mp hh
  have hb := coveSurvivors_count hk hd
  have ha := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) k.primeCounting)
  have hg := mul_le_mul_of_nonneg_right hs (hl.le.trans hu)
  have hr := mul_le_mul_of_nonneg_right hb (hl.le.trans hu)
  linarith

theorem covePrefix_uniform {d β : ℝ} (hd : 1 < d) (hb : 1/d < β) (hs : CoveShare d) :
    ∀ᶠ B : ℕ in atTop, ∀ k : ℕ, (B:ℝ)^β ≤ k → k ≤ B →
      (k:ℝ) ≤ 16*log B*(((coveSurvivors B).filter (fun p ↦ p ≤ k)).card:ℝ) := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hs.and (eventually_ge_atTop 32))
  have hp := lt_trans (by positivity : 0 < 1/d) hb
  have ht := (isLittleO_log_rpow_atTop (sub_pos.mpr hb)).tendsto_div_nhds_zero
  have hh := (tendsto_rpow_atTop hp).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_gt_atTop 0,hh.eventually (eventually_ge_atTop (K:ℝ)),
    (ht.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/16))]
      with B hpos hk he k hkb hle
  obtain ⟨ha,h32⟩ := hK k (Nat.cast_le.mp (le_trans hk hkb))
  refine covePrefix h32 hle hd ha (le_trans ?_ hkb)
  change log B / (B:ℝ)^(β-1/d) < 1/16 at he
  rw [rpow_sub (by positivity),div_div_eq_mul_div,div_lt_div_iff₀ (by positivity)
    (by norm_num)] at he
  linarith

end MersennePrimes
