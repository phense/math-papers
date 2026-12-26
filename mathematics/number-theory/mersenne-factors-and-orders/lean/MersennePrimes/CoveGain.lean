module

public import MersennePrimes.CoveLower
import Mathlib.Tactic

/-! A single use of the simultaneous prime-power estimate gives a strict harmonic gain. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

@[expose] def CovePowerShare : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ < 1 →
    (1-δ)*(⌊x⌋₊.primeCounting:ℝ) ≤
      (((Nat.primesLE ⌊x⌋₊).filter (fun p : ℕ ↦ (p:ℝ)^(1+c*δ) <
        ((mersenne p).minFac:ℝ))).card:ℝ)

theorem coveGain_share (hs : CovePowerShare) : ∃ d : ℝ, 1 < d ∧ CoveShare d := by
  obtain ⟨c,hc,hh⟩ := hs
  refine ⟨1+c*(1/2),by linarith,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hh] with k hk
  have he := hk (1/2) (by norm_num) (by norm_num)
  rw [Nat.floor_natCast] at he
  unfold covePower
  linarith

theorem coveGain (hs : CovePowerShare) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ B : ℕ in atTop, η ≤ coveHarmonic B := by
  obtain ⟨d,hd,hh⟩ := coveGain_share hs
  obtain ⟨β,hb,hu⟩ := exists_between (show 1/d < 1 from (div_lt_one (by linarith)).mpr hd)
  exact ⟨(1-β)/64,by linarith,coveLower hd hb hu hh⟩

end MersennePrimes
