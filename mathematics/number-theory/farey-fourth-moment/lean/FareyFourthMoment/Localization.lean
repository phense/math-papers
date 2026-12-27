-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Quarter
import Mathlib.Tactic

/-!
# Common hypotheses for the integral over the cells

The RH argument gives d = 2. A fourth-power summable envelope gives d = 1.
The complementary integral is treated separately in both proofs.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Filter MeasureTheory Topology Set

structure Localization where
  C : ℝ
  pos : 0 < C
  d : ℕ
  hd : 0 < d
  uniform : ∀ {N : ℕ}, 1 ≤ N → ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → |U N x| ≤ 4 * C
  major_point : ∀ {N : ℕ}, 1 ≤ N → ∀ {i : Index}, i ∈ windows N →
    ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) (H N) →
      |U N (point N i t) - wave i t| ≤ 23 * C / H N ^ (d+2)
  integrable : IntegrableOn (fun t ↦ F t ^ 4) (Ioi (0 : ℝ))

def Control.localization (b : Control) : Localization where
  C := b.C
  pos := b.pos
  d := 2
  hd := by decide
  uniform := b.uniform
  major_point := b.major_point
  integrable := b.integrable

def Quarter.localization (c : Quarter)
    (hi : IntegrableOn (fun t ↦ F t ^ 4) (Ioi (0 : ℝ))) : Localization := by
  have hp := c.pos
  refine ⟨2 * c.C, by positivity, 1, by decide, ?_, ?_, hi⟩
  · intro N hN x hx
    exact (c.uniform hN hx).trans (by linarith)
  · intro N hN i hi t ht
    have := H_pos hN
    exact (c.major_point hN hi ht).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

theorem Envelope.localization (b : Envelope) :
    ∃ p : Localization, p.d = 1 := by
  obtain ⟨C,hc,hm⟩ := b.power_bound
  let c : Quarter := ⟨C,hc,hm⟩
  exact ⟨c.localization b.profile_integrable, rfl⟩

theorem Localization.profile_bound (b : Localization) {t : ℝ} (ht : 0 ≤ t) :
    |F t| ≤ 4 * b.C := by
  refine le_of_tendsto (profile_limit ht).abs ?_
  filter_upwards [eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop t)] with N hN htN
  exact b.uniform hN ⟨by positivity,div_le_one_of_le₀ htN (Nat.cast_nonneg _)⟩

theorem Localization.wave_bound (b : Localization) {i : Index} (hq : 0 < i.1)
    {t : ℝ} (ht : 0 ≤ t) : |wave i t| ≤ 4 * b.C := by
  have hq' : (1 : ℝ) ≤ i.1 := by exact_mod_cast hq
  have he := (div_le_self (abs_nonneg (F t)) hq').trans (b.profile_bound ht)
  unfold wave
  split <;> simpa only [abs_neg, abs_div, Nat.abs_cast] using he

theorem Localization.profile_integral_limit (b : Localization) :
    Tendsto (fun N ↦ ∫ t in (0 : ℝ)..H N, F t ^ 4) atTop (𝓝 I) :=
  intervalIntegral_tendsto_integral_Ioi 0 b.integrable H_tendsto

end FareyFourthMoment
