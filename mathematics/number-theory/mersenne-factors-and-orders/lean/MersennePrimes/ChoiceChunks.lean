module

public import MersennePrimes.ChoiceHits
import Mathlib.Tactic

/-! Count complete periods and bound the final incomplete interval. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem choiceHits_bound (R : ℕ → Finset ℕ) (D : Finset ℕ) (N : ℕ) :
    (choiceHits R D N).card ≤ N :=
  (card_filter_le _ _).trans_eq (card_range _)

theorem choiceHits_add (R : ℕ → Finset ℕ) (D : Finset ℕ) (N : ℕ) :
    (choiceHits R D ((∏ p ∈ D, p)+N)).card =
      (choiceHits R D (∏ p ∈ D, p)).card + (choiceHits R D N).card := by
  let d := ∏ p ∈ D, p
  let f (n : ℕ) := if ∀ p ∈ D, n%p ∈ R p then (1:ℕ) else 0
  have he (k : ℕ) : (choiceHits R D k).card = ∑ n ∈ range k, f n := by
    unfold f
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    rfl
  rw [he,he,he,sum_range_add]
  refine congrArg (_+·) (sum_congr rfl fun n _ ↦ ?_)
  have hh : d+n ≡ n [MOD d] := by simp [Nat.ModEq]
  change f (d+n) = f n
  unfold f
  by_cases h : ∀ p ∈ D, n%p ∈ R p
  · rw [ite_eq_left ((choiceHits_modEq (R := R) hh).mpr h),ite_eq_left h]
  · rw [ite_eq_right (mt (choiceHits_modEq (R := R) hh).mp h),ite_eq_right h]

theorem choiceHits_chunks (R : ℕ → Finset ℕ) (D : Finset ℕ) (r k : ℕ) :
    (choiceHits R D (r+(∏ p ∈ D, p)*k)).card =
      (choiceHits R D r).card + (choiceHits R D (∏ p ∈ D, p)).card*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,← add_assoc,add_comm (r+_),choiceHits_add,ih]
    omega

theorem choiceHits_remainder (R : ℕ → Finset ℕ) {D : Finset ℕ}
    (hd : 0 < ∏ p ∈ D, p) (N : ℕ) :
    let d := ∏ p ∈ D, p
    |((choiceHits R D N).card:ℝ)-(N:ℝ)*((choiceHits R D d).card/(d:ℝ))| ≤ d := by
  let d := ∏ p ∈ D, p
  let r := N%d
  let k := N/d
  have he : N = r+d*k := (Nat.mod_add_div N d).symm
  have hr : r < d := Nat.mod_lt N hd
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr ((choiceHits_bound R D r).trans hr.le)
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr (choiceHits_bound R D d)
  have h₃ : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have h₄ : (r:ℝ)*((choiceHits R D d).card/(d:ℝ)) ≤ d :=
    (mul_le_of_le_one_right (Nat.cast_nonneg _) ((div_le_one h₃).mpr h₂)).trans (Nat.cast_le.mpr hr.le)
  have h₅ : 0 ≤ (r:ℝ)*((choiceHits R D d).card/(d:ℝ)) :=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) h₃.le)
  change |((choiceHits R D N).card:ℝ)-(N:ℝ)*((choiceHits R D d).card/(d:ℝ))| ≤ d
  rw [he,choiceHits_chunks,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_mul]
  change |((choiceHits R D r).card:ℝ)+(choiceHits R D d).card*(k:ℝ) -
    ((r:ℝ)+d*(k:ℝ))*((choiceHits R D d).card/(d:ℝ))| ≤ d
  rw [add_mul,mul_comm (d:ℝ),mul_assoc,mul_div_cancel₀ _ h₃.ne']
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) (choiceHits R D r).card],by linarith⟩

end MersennePrimes
