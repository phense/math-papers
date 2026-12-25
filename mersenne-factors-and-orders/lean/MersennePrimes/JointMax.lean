module

public import MersennePrimes.JointScreened
import Mathlib.Tactic

/-! A maximal divisor of the residual index, and the obstruction to increasing it. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset

open scoped Classical

theorem joint_max_index {q : ℕ} (hd : orderOf (2 : ZMod q) ∣ q-1) {z : ℝ} (hz : 1 ≤ z) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ z^2 ∧ splitTest m q ∧
      ∀ a : ℕ, 0 < a → (a:ℝ) ≤ z^2 → splitTest a q → a ≤ m := by
  let S := (Icc 1 ⌊z^2⌋₊).filter (fun m ↦ splitTest m q)
  have he (m : ℕ) : m ∈ S ↔ 0 < m ∧ (m:ℝ) ≤ z^2 ∧ splitTest m q := by
    unfold S
    rw [mem_filter,mem_Icc,Nat.le_floor_iff (sq_nonneg _)]
    exact and_assoc
  have hs : S.Nonempty := by
    refine ⟨1,(he 1).mpr ⟨by decide,?_,?_⟩⟩
    · simpa only [Nat.cast_one] using one_le_pow₀ (n := 2) hz
    · rwa [splitTest_product,one_mul]
  obtain ⟨hm,hu,ht⟩ := (he _).mp (max'_mem S hs)
  exact ⟨_,hm,hu,ht,fun a ha hb hc ↦ le_max' S a ((he _).mpr ⟨ha,hb,hc⟩)⟩

theorem joint_index_step {q m l : ℕ} (hs : splitTest m q) (hl : l.Prime)
    (hd : l ∣ q-1) (hm : ¬ l ∣ m) (ho : ¬ l ∣ orderOf (2 : ZMod q)) :
    splitTest (l*m) q := by
  have hc : l.Coprime (m*orderOf (2 : ZMod q)) :=
    hl.coprime_iff_not_dvd.mpr (fun h ↦ (hl.dvd_mul.mp h).elim hm ho)
  rw [splitTest_product,mul_assoc]
  exact hc.mul_dvd_of_dvd_of_dvd hd ((splitTest_product m q).mp hs)

theorem joint_max_avoid {q m l : ℕ} {z : ℝ} (hz : 1 ≤ z) (hm : 0 < m) (hu : (m:ℝ) ≤ z)
    (hs : splitTest m q)
    (hmax : ∀ a : ℕ, 0 < a → (a:ℝ) ≤ z^2 → splitTest a q → a ≤ m)
    (hl : l ∈ jointScreen m z) (ho : ¬ l ∣ orderOf (2 : ZMod q)) :
    ¬ l ∣ q-1 := by
  intro hd
  obtain ⟨hp,_,hb,he⟩ := (mem_jointScreen (zero_le_one.trans hz)).mp hl
  have ha : ((l*m:ℕ):ℝ) ≤ z^2 := by
    rw [Nat.cast_mul,sq]
    exact mul_le_mul hb hu (Nat.cast_nonneg _) (zero_le_one.trans hz)
  have hh := hmax (l*m) (Nat.mul_pos hp.pos hm) ha (joint_index_step hs hp hd he ho)
  exact (not_le_of_gt (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm)) hh

end MersennePrimes
