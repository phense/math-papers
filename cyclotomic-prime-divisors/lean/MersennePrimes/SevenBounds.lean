module

public import MersennePrimes.SevenLevel
import Mathlib.Tactic

/-! Uniform two-sided counts at a fixed positive power of the search bound. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset ArithmeticFunction Filter

@[expose] def sevenProduct (S : Finset ℕ) :=
  ∏ l ∈ S, (1-residueWeight l)

theorem seven_bounds :
    ∃ η B : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < B ∧ ∀ᶠ X : ℝ in atTop,
      ∀ S : Finset ℕ, (∀ l ∈ S, l.Prime ∧ 3 ≤ l ∧ (l:ℝ) ≤ X^η) →
        7/32*(X/log X)*sevenProduct S - B*(X/(log X)^3) ≤ ((sevenSift X S).card:ℝ) ∧
        ((sevenSift X S).card:ℝ) ≤ 9/32*(X/log X)*sevenProduct S + B*(X/(log X)^3) := by
  obtain ⟨C,hC,h⟩ := seven_sieve
  obtain ⟨u,η,hu,hη,hη',hcu,hlevel⟩ := seven_level hC
  obtain ⟨B,hB,hb⟩ := seven_bombieri
  refine ⟨η,B,hη,hη',hB,?_⟩
  filter_upwards [hlevel,hb,seven_main,eventually_ge_atTop (2:ℝ)] with X hy he hm hx
  intro S hs
  have hp : 0 ≤ sevenProduct S := seven_product_nonneg (fun l hl ↦
    ⟨(hs l hl).1,(hs l hl).2.1⟩)
  have hl := TauCeti.Real.logIntegral_nonneg hx
  have hv := h hx hy.1 hu hy.2 hs
  have h' := hv.trans (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcu (by positivity : 0 ≤ TauCeti.Real.logIntegral X/4)) hp) he)
  have h₁ := mul_le_mul_of_nonneg_right hm.1 hp
  have h₂ := mul_le_mul_of_nonneg_right hm.2 hp
  have h₀ : 0 ≤ X/log X * sevenProduct S :=
    mul_nonneg (div_nonneg (by linarith) (log_nonneg (by linarith))) hp
  unfold sevenProduct at *
  constructor <;> linarith only [h₀,h₁,h₂,(abs_le.mp h').1,(abs_le.mp h').2]

@[expose] def sevenWindow (X : ℝ) (S : Finset ℕ) :=
  (sevenSift (2*X) S) \ (sevenSift X S)

theorem mem_sevenWindow {X : ℝ} (hx : 0 ≤ X) {S : Finset ℕ} {q : ℕ} :
    q ∈ sevenWindow X S ↔ q.Prime ∧ X < q ∧ (q:ℝ) ≤ 2*X ∧ q ≡ 7 [MOD 8] ∧
      ∀ l ∈ S, ¬ l ∣ q-1 := by
  rw [sevenWindow,Finset.mem_sdiff]
  simp only [sevenSift,sevenPrimes,Finset.mem_filter,Nat.mem_primesLE,
    Nat.le_floor_iff hx,Nat.le_floor_iff (by positivity : 0 ≤ 2*X),← not_le (a := (q:ℝ)) (b := X)]
  tauto

end MersennePrimes
