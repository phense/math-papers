module

public import MersennePrimes.CoveCycle
import Mathlib.Tactic

/-! A bounded remainder for arbitrary sample lengths. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

@[expose] def coveSample (B N : ℕ) :=
  (((range N).filter (fun n ↦ (mersenne n).Coprime B.factorial)).card:ℝ)

theorem coveSample_bounds (B N : ℕ) : 0 ≤ coveSample B N ∧ coveSample B N ≤ N := by
  refine ⟨by unfold coveSample; positivity,?_⟩
  exact Nat.cast_le.mpr ((card_filter_le _ _).trans_eq (card_range _))

theorem coveRate_mul (B : ℕ) : B.factorial*coveRate B = coveSample B B.factorial := by
  have hh := Nat.factorial_pos B
  rw [coveRate,mul_div_cancel₀ _ (by positivity : (B.factorial:ℝ) ≠ 0)]
  rfl

theorem coveRate_bounds (B : ℕ) : 0 ≤ coveRate B ∧ coveRate B ≤ 1 := by
  have hh := Nat.factorial_pos B
  have ht := coveSample_bounds B B.factorial
  rw [← coveRate_mul] at ht
  exact ⟨nonneg_of_mul_nonneg_right ht.1 (by positivity),
    le_of_mul_le_mul_left (by rw [mul_one]; exact ht.2) (by positivity : (0:ℝ) < B.factorial)⟩

theorem coveSample_shift {B : ℕ} (hb : 3 ≤ B) (N : ℕ) :
    coveSample B (B.factorial+N) = coveSample B B.factorial + coveSample B N := by
  have he (m : ℕ) : coveSample B m = ∑ n ∈ range m, coveFlag B n := by
    rw [coveSample,← sum_boole]
    rfl
  rw [he,he,he,sum_range_add]
  congr 1
  exact sum_congr rfl fun n _ ↦ by rw [add_comm]; exact coveCycle hb n

theorem coveSample_error {B : ℕ} (hb : 3 ≤ B) (N : ℕ) :
    |coveSample B N - N*coveRate B| ≤ B.factorial := by
  refine Nat.strong_induction_on N ?_
  intro N ih
  rcases lt_or_ge N B.factorial with ht|ht
  · have he : (N:ℝ) ≤ B.factorial := Nat.cast_le.mpr ht.le
    have hh := coveSample_bounds B N
    have hl := coveRate_bounds B
    exact abs_le.mpr ⟨by nlinarith [Nat.cast_nonneg (α:=ℝ) N],
        by nlinarith [Nat.cast_nonneg (α:=ℝ) N]⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ht
  have hh := ih m (Nat.lt_add_of_pos_left (Nat.factorial_pos B))
  rw [coveSample_shift hb,Nat.cast_add,add_mul,coveRate_mul,add_sub_add_left_eq_sub]
  exact hh

end MersennePrimes
