-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Transfer
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic

/-!
# Reflection and the complement of the rational arcs
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Finset

/-- Keeping the atom term makes the reflection identity valid at every jump. -/
theorem reflection {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Rat.fareyDiscrepancy N (1 - x) + Rat.fareyDiscrepancy N x =
      (#((Rat.fareyFinset N).filter fun r : ℚ ↦ (r : ℝ) = x) : ℝ) - 1 := by
  have he : #((Rat.fareyFinset N).filter fun r : ℚ ↦ x ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1) =
      #((Rat.fareyFinset N).filter fun r : ℚ ↦ 0 ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1-x) := by
    refine card_bij' (fun r _ ↦ 1-r) (fun r _ ↦ 1-r) ?_ ?_ (fun _ _ ↦ by ring) (fun _ _ ↦ by ring)
    · intro r hr
      obtain ⟨hr, h1, h2⟩ := mem_filter.mp hr
      refine mem_filter.mpr ⟨Rat.one_sub_mem_fareyFinset_iff.mpr hr, ?_⟩
      push_cast; constructor <;> linarith
    · intro r hr
      obtain ⟨hr, h1, h2⟩ := mem_filter.mp hr
      refine mem_filter.mpr ⟨Rat.one_sub_mem_fareyFinset_iff.mpr hr, ?_⟩
      push_cast; constructor <;> linarith
  have hz : ((Rat.fareyFinset N).filter fun r : ℚ ↦ (r : ℝ) = 0) = {0} := by
    ext r
    simp only [mem_filter, mem_singleton, Rat.cast_eq_zero]
    exact ⟨And.right, fun h ↦ ⟨h.symm ▸ Rat.zero_mem_fareyFinset hN, h⟩⟩
  have h1 := Rat.card_fareyFinset_filter_Icc_add_fareyCount N hx.1 hx.2
  have h2 := Rat.card_fareyFinset_filter_Icc_add_fareyCount N (le_refl (0 : ℝ)) (sub_nonneg.mpr hx.2)
  rw [hz, card_singleton, Rat.fareyCount_zero_right, add_zero] at h2
  rw [he, h2] at h1
  have hh := congrArg (Nat.cast : ℕ → ℝ) h1
  push_cast at hh
  rw [Rat.fareyDiscrepancy_def, Rat.fareyDiscrepancy_def]
  linarith

theorem reflect_U {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |U N (1-x) + U N x| ≤ 1 / (N : ℝ) := by
  have hcard : #((Rat.fareyFinset N).filter fun r : ℚ ↦ (r : ℝ) = x) ≤ 1 :=
    card_le_one.mpr fun _ h _ h' ↦
      Rat.cast_injective ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm)
  rw [U, U, ← add_div, reflection hN hx, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hc : (#((Rat.fareyFinset N).filter fun r : ℚ ↦ (r : ℝ) = x) : ℝ) ≤ 1 := by
    exact_mod_cast hcard
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ)
    #((Rat.fareyFinset N).filter fun r : ℚ ↦ (r : ℝ) = x)]

/-- A reduced approximation with the strict inequality needed at the outer edges. -/
theorem dirichlet_window {N : ℕ} {S x : ℝ} (hs : 1 ≤ S) (hsN : S ≤ N)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ a q : ℕ, 0 < q ∧ a ≤ q ∧ Nat.Coprime a q ∧ (q : ℝ) ≤ N / S ∧
      |(q : ℝ) * x - a| < S / N := by
  have hp : 0 < S := by linarith
  have hn : (0 : ℝ) < N := by linarith
  have hr : 1 ≤ (N : ℝ) / S := (one_le_div hp).mpr hsN
  let L := ⌊(N : ℝ) / S⌋₊
  have hL : 0 < L := Nat.le_floor (by simpa using hr : ((1 : ℕ) : ℝ) ≤ (N : ℝ) / S)
  obtain ⟨r, hrx, hrl⟩ := Real.exists_rat_abs_sub_le_and_den_le x hL
  have hq : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hcast : (r : ℝ) * r.den = r.num := by
    rw [Rat.cast_def, div_mul_cancel₀ _ hq.ne']
  have he : |(r.den : ℝ) * x - r.num| < S / N := by
    calc
      _ = |x - r| * (r.den : ℝ) := by
        conv_rhs => rw [← abs_of_pos hq, ← abs_mul, sub_mul, hcast, mul_comm x]
      _ ≤ 1 / ((L + 1 : ℝ) * r.den) * r.den :=
        mul_le_mul_of_nonneg_right hrx hq.le
      _ = 1 / (L + 1 : ℝ) := by field_simp
      _ < S / N := by
        have hfl : (N : ℝ) / S < L + 1 := Nat.lt_floor_add_one _
        rw [div_lt_div_iff₀ (by positivity) hn]
        linarith [(div_lt_iff₀ hp).mp hfl]
  have hlt : |(r.den : ℝ) * x - r.num| < 1 := he.trans_le (div_le_one_of_le₀ hsN hn.le)
  obtain ⟨hl, hu⟩ := abs_lt.mp hlt
  have h1 : (-1 : ℤ) < r.num := by
    have hh : (-1 : ℝ) < r.num := by linarith [mul_nonneg hq.le hx.1]
    exact_mod_cast hh
  have h2 : r.num < (r.den : ℤ) + 1 := by
    have hh : (r.num : ℝ) < r.den + 1 := by linarith [mul_le_of_le_one_right hq.le hx.2]
    exact_mod_cast hh
  refine ⟨r.num.natAbs, r.den, r.den_pos, by omega, r.reduced,
    (Nat.cast_le.mpr hrl).trans (Nat.floor_le (by positivity)), ?_⟩
  have hnum : (r.num.natAbs : ℝ) = r.num := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega : 0 ≤ r.num)]
  rwa [hnum]

/-- The extra center and edge points cost nothing. Allowing them avoids all null-set
exceptions in the supremum bound. -/
def Away (N : ℕ) (S x : ℝ) : Prop :=
  ∀ a q : ℕ, 0 < q → a ≤ q → a.Coprime q → (q : ℝ) ≤ S →
    (q : ℝ) * x = a ∨ S / N ≤ |(q : ℝ) * x - a|

private theorem Control.side (b : Control) {N q a : ℕ} {S x y : ℝ}
    (hs : 1 ≤ S) (hsN : S ≤ N) (hsq : S ^ 2 ≤ N)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hq : 0 < q) (ha : Nat.Coprime a q)
    (hqS : (q : ℝ) ≤ N / S) (hxy : (q : ℝ) * x = a + y)
    (hy : 0 ≤ y) (hyS : y ≤ S / N) (hlarge : S < q ∨ y = 0) :
    |U N x| ≤ 16 * b.C * saving S := by
  have hp : 0 < S := by linarith
  have hn : (0 : ℝ) < N := by linarith
  have hN : 1 ≤ N := by exact_mod_cast hs.trans hsN
  have hy' : y ≤ 1 / S := hyS.trans ((div_le_div_iff₀ hn hp).mpr (by nlinarith))
  have hT := b.transfer hs hsN hq ha hqS hx hxy hy hy'
  have hc := b.pos
  have hv := saving_pos hp
  have hh : |U N y / q| ≤ 4 * b.C * saving S := by
    rcases hlarge with hl | rfl
    · have hqp : (0 : ℝ) < q := by linarith
      rw [abs_div, abs_of_pos hqp, div_eq_mul_one_div]
      exact mul_le_mul (b.uniform hN ⟨hy, hyS.trans (div_le_one_of_le₀ hsN hn.le)⟩)
        ((one_div_le_one_div_of_le hp hl.le).trans (inv_le_saving hs)) (by positivity) (by positivity)
    · simp only [U, Rat.fareyDiscrepancy_zero_right, zero_div, abs_zero]
      positivity
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hh).1, (abs_le.mp hh).2,
    (abs_le.mp hT).1, (abs_le.mp hT).2]

theorem Control.minor (b : Control) {N : ℕ} {S x : ℝ} (hs : 1 ≤ S) (hsN : S ≤ N)
    (hsq : S ^ 2 ≤ N) (hx : x ∈ Set.Icc (0 : ℝ) 1) (haway : Away N S x) :
    |U N x| ≤ 17 * b.C * saving S := by
  have hN : 1 ≤ N := by exact_mod_cast hs.trans hsN
  obtain ⟨a,q,hq,ha,hcop,hqs,he⟩ := dirichlet_window hs hsN hx
  have hlarge : S < q ∨ |(q : ℝ) * x - a| = 0 := by
    by_cases h : S < q
    · exact Or.inl h
    · exact Or.inr (abs_eq_zero.mpr (sub_eq_zero.mpr
        ((haway a q hq ha hcop (le_of_not_gt h)).resolve_right (not_le.mpr he))))
  have hcp := b.pos
  have hsp := saving_pos (lt_of_lt_of_le zero_lt_one hs)
  rcases le_total (a : ℝ) (q * x) with h | h
  · have hh := b.side hs hsN hsq hx hq hcop hqs
      (show (q : ℝ) * x = a + |(q : ℝ) * x - a| by rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring)
      (abs_nonneg _) he.le hlarge
    nlinarith
  · have hx' : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
    have hh := b.side hs hsN hsq hx' hq ((Nat.coprime_self_sub_left ha).mpr hcop) hqs
      (show (q : ℝ) * (1-x) = ((q-a : ℕ) : ℝ) + |(q : ℝ) * x - a| by
        rw [Nat.cast_sub ha, abs_of_nonpos (sub_nonpos.mpr h)]; ring)
      (abs_nonneg _) he.le hlarge
    obtain ⟨hl, hu⟩ := abs_le.mp ((reflect_U hN hx).trans (b.tiny hs hsN))
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hh).1, (abs_le.mp hh).2]

end FareyFourthMoment
