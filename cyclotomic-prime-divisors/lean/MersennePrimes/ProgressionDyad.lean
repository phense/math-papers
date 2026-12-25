module

public import MersennePrimes.ProgressionBounds
public import MersennePrimes.SevenDiscount
import Mathlib.Tactic

/-! A uniform lower sieve in any fixed reduced class, on an entire dyadic interval. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

@[expose] def progressionDyad (a M : ℕ) (X : ℝ) (S : Finset ℕ) :=
  progressionSift a M (2*X) S \ progressionSift a M X S

theorem mem_progressionDyad {a M : ℕ} {X : ℝ} (hx : 0 ≤ X) {S : Finset ℕ} {q : ℕ} :
    q ∈ progressionDyad a M X S ↔ q.Prime ∧ X < q ∧ (q:ℝ) ≤ 2*X ∧ q ≡ a [MOD M] ∧
      ∀ l ∈ S, ¬ l ∣ q-1 := by
  rw [progressionDyad,Finset.mem_sdiff]
  simp only [progressionSift,predecessorPrimes,Finset.mem_filter,Nat.mem_primesLE,
    Nat.le_floor_iff hx,Nat.le_floor_iff (by positivity : 0 ≤ 2*X),← not_le (a := (q:ℝ)) (b := X)]
  tauto

theorem progression_window :
    ∃ η B : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < B ∧ ∀ a M : ℕ, a.Coprime M → 0 < M →
      ∀ᶠ X : ℝ in atTop, ∀ S : Finset ℕ,
        (∀ l ∈ S, l.Prime ∧ 3 ≤ l ∧ (l:ℝ) ≤ X^η ∧ M.Coprime l) →
        1/10*(X/log X)*sevenProduct S - (M.totient*B)*(X/(log X)^3) ≤
          M.totient*((progressionDyad a M X S).card:ℝ) := by
  obtain ⟨η,B,hη,hu,hB,h⟩ := progression_bounds
  have ht : Tendsto (fun X : ℝ ↦ 2*X) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  refine ⟨η,3*B,hη,hu,by positivity,fun a M ha hm ↦ ?_⟩
  filter_upwards [h a M ha hm,ht.eventually (h a M ha hm),seven_ratio,eventually_gt_atTop 1]
    with X he he' hr hx S hs
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  have hp : 0 ≤ sevenProduct S := seven_product_nonneg (fun l h ↦
    ⟨(hs l h).1,(hs l h).2.1⟩)
  have hh := (he S hs).2
  have ht' := (he' S (fun l h ↦ ⟨(hs l h).1,(hs l h).2.1,
    (hs l h).2.2.1.trans (Real.rpow_le_rpow hx0.le (by linarith) hη.le),(hs l h).2.2.2⟩)).1
  have hcard : ((progressionSift a M (2*X) S).card:ℝ) ≤
      ((progressionDyad a M X S).card:ℝ) + ((progressionSift a M X S).card:ℝ) := by
    norm_cast
    exact card_le_card_sdiff_add_card
  have hmain := mul_le_mul_of_nonneg_right hr.1 hp
  have herr := mul_le_mul_of_nonneg_left hr.2 (by positivity : 0 ≤ M.totient*B)
  have h₀ : 0 ≤ X/log X * sevenProduct S := by positivity
  linarith only [mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg M.totient),hh,ht',hmain,herr,h₀]

theorem progression_dyad_lower :
    ∃ η c : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < c ∧ ∀ a M : ℕ, a.Coprime M → 0 < M →
      ∀ᶠ X : ℝ in atTop, ∀ S : Finset ℕ,
        (∀ l ∈ S, l.Prime ∧ 3 ≤ l ∧ (l:ℝ) ≤ X^η ∧ M.Coprime l) →
        c*(X/(log X)^2) ≤ M.totient*((progressionDyad a M X S).card:ℝ) := by
  obtain ⟨η,B,hη,hu,_,h⟩ := progression_window
  obtain ⟨c,hc,he⟩ := seven_product_lower zero_le_one le_rfl
  refine ⟨η,c/20,hη,hu,by positivity,fun a M ha hm ↦ ?_⟩
  filter_upwards [h a M ha hm,he,seven_absorb (B := M.totient*B) le_rfl hc,
    eventually_gt_atTop 1] with X hw he ha' hx S hs
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  have hp := he S (fun l hl ↦ ⟨(hs l hl).1,(hs l hl).2.1,
    (hs l hl).2.2.1.trans ((Real.rpow_le_rpow_of_exponent_le hx.le hu).trans_eq (Real.rpow_one X))⟩)
  simp only [one_mul] at hp
  rw [show (1:ℝ)+1 = 2 by norm_num,Real.rpow_two] at ha'
  exact ha'.trans ((sub_le_sub (mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ 1/10*(X/log X))) le_rfl).trans (hw S hs))

end MersennePrimes
