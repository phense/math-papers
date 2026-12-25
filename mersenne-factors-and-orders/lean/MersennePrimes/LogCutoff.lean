module

public import MersennePrimes.KummerBounds
import Mathlib.Tactic

/-! A logarithmic lower cutoff and a fixed power upper cutoff for tests on the order. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

@[expose] def cutoffPower : ℝ := 1/2000000

theorem cutoffPower_range :
    0 < cutoffPower ∧ cutoffPower < 1/50 ∧ cutoffPower < 1/2 := by norm_num [cutoffPower]

@[expose] def cutoffPrimes (X : ℝ) :=
  Nat.primesLE ⌊X^cutoffPower⌋₊ \ Nat.primesLE ⌊2*log X⌋₊

theorem mem_cutoffPrimes {X : ℝ} (hx : 1 < X) {l : ℕ} :
    l ∈ cutoffPrimes X ↔ l.Prime ∧ 2*log X < l ∧ (l:ℝ) ≤ X^cutoffPower := by
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  constructor
  · intro hm
    obtain ⟨hl1,hl2⟩ := mem_sdiff.mp hm
    obtain ⟨he,hp⟩ := Nat.mem_primesLE.mp hl1
    exact ⟨hp,lt_of_not_ge (fun ht ↦ hl2 (Nat.mem_primesLE.mpr ⟨Nat.le_floor ht,hp⟩)),
      (Nat.le_floor_iff (by positivity)).mp he⟩
  rintro ⟨hp,hl',hu⟩
  exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hu,hp⟩,fun h ↦
    hl'.not_ge ((Nat.le_floor_iff (by positivity)).mp (Nat.mem_primesLE.mp h).1)⟩

theorem cutoffPrimes_card {X : ℝ} (hx : 1 < X) :
    ((cutoffPrimes X).card:ℝ) ≤ X^cutoffPower := by
  have h : cutoffPrimes X ⊆ Icc 1 ⌊X^cutoffPower⌋₊ := by
    intro l hl
    obtain ⟨hp,_,he⟩ := (mem_cutoffPrimes hx).mp hl
    exact mem_Icc.mpr ⟨hp.one_le,Nat.le_floor he⟩
  have hx0 := zero_lt_one.trans hx
  have hu := card_le_card h
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hu
  exact (Nat.le_floor_iff (by positivity)).mp hu

theorem cutoffPrimes_sieve :
    ∀ᶠ X : ℝ in atTop, ∀ l ∈ cutoffPrimes X, l.Prime ∧ 3 ≤ l ∧ (l:ℝ) ≤ X^(1/50:ℝ) := by
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 2),eventually_gt_atTop 1]
    with X h hx l hl
  obtain ⟨hp,he,hu⟩ := (mem_cutoffPrimes hx).mp hl
  exact ⟨hp,by exact_mod_cast (show (3:ℝ) ≤ l by linarith),
    hu.trans (Real.rpow_le_rpow_of_exponent_le hx.le cutoffPower_range.2.1.le)⟩

theorem cutoffPrimes_level :
    ∀ᶠ X : ℝ in atTop, 2*log X ≤ X^cutoffPower := by
  have he := (isLittleO_log_rpow_atTop cutoffPower_range.1).bound (by norm_num : (0:ℝ) < 1/2)
  filter_upwards [he,eventually_gt_atTop 1] with X h hx
  have hx0 := zero_lt_one.trans hx
  rw [Real.norm_of_nonneg (log_pos hx).le,Real.norm_of_nonneg (by positivity)] at h
  linarith

end MersennePrimes
