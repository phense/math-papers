module

public import EulerIdonealNumbers.Criterion
public import Mathlib.Data.ZMod.Basic

/-!
# A square root modulo a small prime gives a primitive form
-/

public section

namespace MathPapers.EulerIdonealNumbers

theorem Idoneal.nonsquare {n p : ℕ} (hi : Idoneal n) (hp : p.Prime)
    (hd : ¬ p ∣ 4 * n) (hl : p * p ≤ n) : ¬ IsSquare (-(n : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by rintro rfl; exact hd (by omega)
  have ho := hp.odd_of_ne_two hp2
  have hn : (n : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h ↦ hd (dvd_mul_of_dvd_right h 4)
  rintro ⟨r, hr⟩
  have hr0 : r ≠ 0 := by intro h; simp [h, hn] at hr
  have : NeZero r := ⟨hr0⟩
  have hex : ∃ t : ZMod p, -(n : ZMod p) = t * t ∧ 0 < t.val ∧ 2 * t.val < p := by
    by_cases h : 2 * r.val < p
    · exact ⟨r, hr, ZMod.val_pos.mpr hr0, h⟩
    refine ⟨-r, by simpa using hr, ZMod.val_pos.mpr (neg_ne_zero.mpr hr0), ?_⟩
    rw [ZMod.val_neg_of_ne_zero]
    obtain ⟨k, hk⟩ := ho
    omega
  obtain ⟨t, ht, hpos, hlt⟩ := hex
  refine not_idoneal_of_dvd hpos hlt ?_ hl ?_ hi
  · exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hlt)).gcd_eq_one
  · rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val, ← ht, add_neg_cancel]

end MathPapers.EulerIdonealNumbers
