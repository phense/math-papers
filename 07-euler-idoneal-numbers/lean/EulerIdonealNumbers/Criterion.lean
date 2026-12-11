module

public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

/-!
# An arithmetic test for a primitive reduced form in the interior

The middle coefficient is written as twice a positive integer. Negating it gives
the other representative of the inverse pair. See `Forms` for the Picard group.
-/

@[expose] public section

namespace MathPapers.EulerIdonealNumbers

/-- A primitive form `(a, 2b, c)` of discriminant `-4n` with strict inequalities. -/
def Witness (n a b c : ℕ) : Prop :=
  0 < b ∧ 2 * b < a ∧ a < c ∧ a * c = n + b * b ∧ a.gcd ((2 * b).gcd c) = 1

/-- The reduced-form definition of an idoneal number. -/
def Idoneal (n : ℕ) : Prop :=
  0 < n ∧ ∀ a b c, ¬ Witness n a b c

theorem Witness.bound {n a b c : ℕ} (h : Witness n a b c) :
    a ≤ Nat.sqrt (4 * n / 3) := by
  obtain ⟨hb, ha, hc, he, -⟩ := h
  apply Nat.le_sqrt.mpr
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
  nlinarith [Nat.mul_self_le_mul_self ha.le, Nat.mul_le_mul_left a hc.le]

/-- Search over the leading and middle coefficients only. -/
def hasWitness (n : ℕ) : Bool :=
  (List.range (Nat.sqrt (4 * n / 3) + 1)).any fun a ↦
    (List.range ((a + 1) / 2)).any fun b ↦
      let c := (n + b * b) / a
      decide (0 < b ∧ a < c ∧ a * c = n + b * b ∧ a.gcd ((2 * b).gcd c) = 1)

theorem hasWitness_iff (n : ℕ) : hasWitness n = true ↔ ∃ a b c, Witness n a b c := by
  simp only [hasWitness, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨a, -, b, hb, hp, hc, he, hg⟩
    exact ⟨a, b, _, hp, by omega, hc, he, hg⟩
  · rintro ⟨a, b, c, hw⟩
    have hu := hw.bound
    obtain ⟨hb, ha, hc, he, hg⟩ := hw
    refine ⟨a, by omega, b, by omega, ?_⟩
    rw [← he, Nat.mul_div_cancel_left _ (by omega : 0 < a)]
    exact ⟨hb, hc, rfl, hg⟩

theorem idoneal_iff {n : ℕ} (hn : 0 < n) :
    Idoneal n ↔ hasWitness n = false := by
  rw [← Bool.not_eq_true, hasWitness_iff]
  simp [Idoneal, hn]

theorem not_idoneal_of_dvd {n a b : ℕ} (hb : 0 < b) (ha : 2 * b < a)
    (hg : a.gcd (2 * b) = 1) (hl : a * a ≤ n) (hd : a ∣ n + b * b) :
    ¬ Idoneal n := by
  intro hi
  apply hi.2 a b ((n + b * b) / a)
  refine ⟨hb, ha, Nat.lt_of_mul_lt_mul_left (a := a) ?_, Nat.mul_div_cancel' hd, ?_⟩
  · rw [Nat.mul_div_cancel' hd]
    exact lt_of_le_of_lt hl (Nat.lt_add_of_pos_right (Nat.mul_pos hb hb))
  · rw [← Nat.gcd_assoc, hg, Nat.gcd_one_left]

end MathPapers.EulerIdonealNumbers
