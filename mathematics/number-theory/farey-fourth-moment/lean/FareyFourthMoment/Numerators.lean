-- SPDX-License-Identifier: CC-BY-4.0
module

public import PaperLib.NumberTheory.Farey.Discrepancy
public import PaperLib.NumberTheory.Farey.TotientAsymptotics
import Mathlib.Tactic

/-!
# Counting by numerator

The endpoint is included. In particular for an integral scaling parameter the
last row can contribute a single point even though its main term vanishes.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Finset

private lemma full_blocks (m k r : ℕ) :
    #{j ∈ Ico k (k + m*r) | m.Coprime j} = m.totient * r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.mul_succ, ← add_assoc,
      ← Ico_union_Ico_eq_Ico (Nat.le_add_right k (m*r)) (Nat.le_add_right _ m),
      filter_union, card_union_of_disjoint
        (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)),
      ih, Nat.filter_coprime_Ico_eq_totient, Nat.mul_succ]

private lemma count_blocks {m : ℕ} (hm : 1 ≤ m) (k n : ℕ) :
    |(#{j ∈ Ico k (k+n) | m.Coprime j} : ℝ) -
        (m.totient : ℝ) * (n / (m : ℝ))| ≤ m := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have ht : (m.totient : ℝ) ≤ m := by exact_mod_cast Nat.totient_le m
  have hl : m.totient * (n / m) ≤ #{j ∈ Ico k (k+n) | m.Coprime j} := by
    rw [← full_blocks m k]
    apply card_le_card
    exact filter_subset_filter _ (Ico_subset_Ico le_rfl (Nat.add_le_add_left (Nat.mul_div_le n m) _))
  have hu := Nat.Ico_filter_coprime_le k n (Nat.ne_of_gt hm)
  have hl' := Nat.cast_le (α := ℝ) |>.mpr hl
  have hu' := Nat.cast_le (α := ℝ) |>.mpr hu
  push_cast at hl' hu'
  have hdiv : ((n / m : ℕ) : ℝ) ≤ n / (m : ℝ) := Nat.cast_div_le
  have hdiv' : (n : ℝ) / m ≤ ((n / m : ℕ) : ℝ) + 1 := by
    have hh : n ≤ (n / m + 1) * m := by
      rw [add_mul, one_mul, mul_comm (n / m)]
      have := Nat.mod_add_div n m
      have := Nat.mod_lt n hm
      omega
    rw [div_le_iff₀ hp]
    exact_mod_cast hh
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg (α := ℝ) m.totient),
    mul_le_mul_of_nonneg_left hdiv' (Nat.cast_nonneg (α := ℝ) m.totient)]

def row (N m : ℕ) (t : ℝ) : Finset ℕ :=
  (Icc ⌈(m : ℝ)*N/t⌉₊ N).filter (Nat.Coprime m)

private theorem row_iff {N m d : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {t : ℝ} (ht : 0 < t) :
    d ∈ row N m t ↔ (m,d) ∈ Nat.coprimeFloorPairs N (t/N) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  have he : ⌈(m : ℝ) * N / t⌉₊ ≤ d ↔ m ≤ ⌊(d : ℝ) * (t/N)⌋₊ := by
    rw [Nat.ceil_le, Nat.le_floor_iff (by positivity), div_le_iff₀ ht, ← mul_div_assoc, le_div_iff₀ hn]
  have h1 : 1 ≤ ⌈(m : ℝ) * N / t⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
  simp only [row, mem_filter, mem_Icc, Nat.mem_coprimeFloorPairs]
  exact ⟨fun h ↦ ⟨⟨h1.trans h.1.1, h.1.2, hm, he.mp h.1.1⟩, h.2⟩,
    fun h ↦ ⟨⟨he.mpr h.1.2.2.2, h.1.2.1⟩, h.2⟩⟩

theorem count_by_numerator {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) (htN : t ≤ N) :
    Rat.fareyCount N (t/N) = ∑ m ∈ Icc 1 ⌊t⌋₊, #(row N m t) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Rat.fareyCount_eq_card_coprimeFloorPairs N (div_le_one_of_le₀ htN hn.le)]
  have he : Set.MapsTo Prod.fst (↑(Nat.coprimeFloorPairs N (t/N)) : Set (ℕ × ℕ)) (↑(Icc 1 ⌊t⌋₊) : Set ℕ) := by
    rintro ⟨m,d⟩ hp
    obtain ⟨⟨_,hd,hm,hu⟩,_⟩ := Nat.mem_coprimeFloorPairs.mp hp
    refine mem_Icc.mpr ⟨hm, hu.trans (Nat.floor_le_floor ?_)⟩
    change (d : ℝ) * (t / N) ≤ t
    rw [← mul_div_assoc, div_le_iff₀ hn, mul_comm t]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) ht.le
  rw [card_eq_sum_card_fiberwise he]
  refine sum_congr rfl fun m hm ↦ ?_
  have h1 := (mem_Icc.mp hm).1
  refine card_bij' (fun p _ ↦ p.2) (fun d _ ↦ (m,d)) ?_ ?_ ?_ ?_
  · rintro ⟨n,d⟩ hp
    have hn' : n = m := (mem_filter.mp hp).2
    subst n
    exact (row_iff hN h1 ht).mpr (mem_filter.mp hp).1
  · intro d hd
    exact mem_filter.mpr ⟨(row_iff hN h1 ht).mp hd, rfl⟩
  · rintro ⟨n,d⟩ hp
    have hh : n = m := (mem_filter.mp hp).2
    exact Prod.ext hh.symm rfl
  · intro d _
    rfl

theorem row_error {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) {t : ℝ}
    (hmt : (m : ℝ) ≤ t) :
    |(#(row N m t) : ℝ) - (N : ℝ) * (m.totient * (1 / (m : ℝ) - 1/t))| ≤ (m : ℝ) + 1 := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  have ht := hp.trans_le hmt
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  let k := ⌈(m : ℝ) * N / t⌉₊
  let n := N + 1 - k
  have hk : k ≤ N := Nat.ceil_le.mpr ((div_le_iff₀ ht).mpr (by nlinarith))
  have hkn : k + n = N + 1 := Nat.add_sub_of_le (by omega)
  have he : row N m t = (Ico k (k+n)).filter (Nat.Coprime m) := by
    rw [hkn]
    ext d
    simp [row, k]
  have hf : (k : ℝ) + n = (N : ℝ) + 1 := by exact_mod_cast hkn
  have hl : (m : ℝ) * N / t ≤ k := Nat.le_ceil _
  have hu : (k : ℝ) < (m : ℝ) * N / t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hh : 0 ≤ (n : ℝ) - (N - m*N/t : ℝ) ∧ (n : ℝ) - (N - m*N/t : ℝ) ≤ 1 :=
    ⟨by linarith, by linarith⟩
  have hr : 0 ≤ (m.totient : ℝ) / m ∧ (m.totient : ℝ) / m ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.totient_le m) hp.le⟩
  have hf' : (m.totient : ℝ) * (n / (m : ℝ)) - N * (m.totient * (1/(m : ℝ) - 1/t)) =
      (m.totient : ℝ) / m * (n - (N - m*N/t : ℝ)) := by field_simp
  have hx := mul_nonneg hr.1 hh.1
  have hy := (mul_le_of_le_one_left hh.1 hr.2).trans hh.2
  rw [he, abs_le]
  obtain ⟨h1,h2⟩ := abs_le.mp (count_blocks hm k n)
  constructor <;> linarith

def F (t : ℝ) : ℝ :=
  (∑ m ∈ Icc 1 ⌊t⌋₊, (m.totient : ℝ) * (1 / (m : ℝ) - 1 / t)) - 3 / Real.pi ^ 2 * t

theorem profile_initial {t : ℝ} (ht : t < 1) : F t = -(3 / Real.pi ^ 2) * t := by
  rw [F, Nat.floor_eq_zero.mpr ht]
  simp

theorem profile_count_error {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) (htN : t ≤ N) :
    |(Rat.fareyCount N (t/N) : ℝ) - N * (F t + 3 / Real.pi ^ 2 * t)| ≤ t * (t+1) := by
  rcases ht.eq_or_lt with rfl | ht'
  · simp [profile_initial zero_lt_one]
  rw [count_by_numerator hN ht' htN, Nat.cast_sum, F, sub_add_cancel,
    mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Icc 1 ⌊t⌋₊, (t + 1) := by
      apply sum_le_sum
      intro m hm
      obtain ⟨h1,h2⟩ := mem_Icc.mp hm
      have hh := (Nat.le_floor_iff ht).mp h2
      exact (row_error hN h1 hh).trans (by linarith)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right (Nat.floor_le ht) (by linarith)

end FareyFourthMoment
