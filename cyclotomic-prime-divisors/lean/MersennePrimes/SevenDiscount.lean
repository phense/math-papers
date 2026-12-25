module

public import MersennePrimes.SevenWindow
public import MersennePrimes.DiscountLower
public import MersennePrimes.SevenProduct
import Mathlib.Tactic

/-! Every discount, including complete sieving, on one common range of small primes. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

@[expose] def sevenDyad (X : ℝ) := sevenWindow X ∅

@[expose] def sevenTests (Y : ℝ) :=
  (Nat.primesLE ⌊Y⌋₊).filter fun l ↦ 3 ≤ l

theorem mem_sevenTests {Y : ℝ} (hy : 0 ≤ Y) {l : ℕ} :
    l ∈ sevenTests Y ↔ l.Prime ∧ 3 ≤ l ∧ (l:ℝ) ≤ Y := by
  rw [sevenTests,mem_filter,Nat.mem_primesLE,Nat.le_floor_iff hy]
  tauto

theorem mem_sevenDyad {X : ℝ} (hx : 0 ≤ X) {q : ℕ} :
    q ∈ sevenDyad X ↔ q.Prime ∧ X < q ∧ (q:ℝ) ≤ 2*X ∧ q ≡ 7 [MOD 8] := by
  simp [sevenDyad,mem_sevenWindow hx]

theorem seven_missed {X : ℝ} (hx : 0 ≤ X) (S : Finset ℕ) :
    missedDivisors (sevenDyad X) S = sevenWindow X S := by
  ext q
  rw [missedDivisors,mem_filter,mem_sevenDyad hx,mem_sevenWindow hx]
  tauto

theorem seven_discounted :
    ∃ η B : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < B ∧ ∀ᶠ X : ℝ in atTop,
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      1/10*(X/log X)*(∏ l ∈ sevenTests (X^η), (1-(1-s)*residueWeight l)) - B*(X/(log X)^3) ≤
        ∑ q ∈ sevenDyad X, divisorDiscount s (sevenTests (X^η)) q := by
  obtain ⟨η,B,hη,hη',hB,h⟩ := seven_window
  refine ⟨η,B,hη,hη',hB,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with X he hx
  intro s hs hs'
  rw [sub_eq_add_neg]
  refine discounted_lower hs hs' _ _ _ _ residueWeight fun T ht ↦ ?_
  rw [seven_missed hx.le,← sub_eq_add_neg]
  exact he T fun l hl ↦ (mem_sevenTests (by positivity)).mp (ht hl)

theorem seven_absorb {b c B : ℝ} (hu : b ≤ 1) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop,
      c/20*(X/(log X)^(1+b)) ≤ 1/10*(X/log X)*(c/(log X)^b)-B*(X/(log X)^3) := by
  filter_upwards [eventually_gt_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    tendsto_log_atTop.eventually (eventually_ge_atTop (20*B/c))] with X hx h h'
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  have he : B*(X/(log X)^3) ≤ c/20*(X/(log X)^(2:ℕ)) := by
    rw [div_le_iff₀ hc] at h'
    field_simp
    linarith
  have hv : c/20*(X/(log X)^(2:ℕ)) ≤ c/20*(X/(log X)^(1+b)) := by
    rw [← Real.rpow_two]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hx0.le (by positivity)
      (Real.rpow_le_rpow_of_exponent_le h (by linarith))) (by positivity)
  have he' : 1/10*(X/log X)*(c/(log X)^b) = 2*(c/20*(X/(log X)^(1+b))) := by
    rw [Real.rpow_add hl,Real.rpow_one]
    field_simp
    ring
  linarith only [he,hv,he']

theorem seven_discount_lower :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
        c*(X/(log X)^(2-s)) ≤ ∑ q ∈ sevenDyad X, divisorDiscount s (sevenTests (X^η)) q := by
  obtain ⟨η,B,hη,hη',_,h⟩ := seven_discounted
  refine ⟨η,hη,hη',fun s hs hs' ↦ ?_⟩
  have hw : 1-s ≤ 1 := by linarith
  obtain ⟨c,hc,h'⟩ := seven_product_lower (sub_nonneg.mpr hs') hw
  refine ⟨c/20,by positivity,?_⟩
  filter_upwards [h,h',seven_absorb (B := B) hw hc,eventually_gt_atTop 1] with X he hp ha hx
  have hx0 := zero_lt_one.trans hx
  have hl := log_pos hx
  have ht := hp (sevenTests (X^η)) (by
    intro l hl'
    have hh := (mem_sevenTests (by positivity : 0 ≤ X^η)).mp hl'
    exact ⟨hh.1,hh.2.1,hh.2.2.trans ((Real.rpow_le_rpow_of_exponent_le hx.le hη').trans_eq
      (Real.rpow_one X))⟩)
  rw [show 2-s = 1+(1-s) by ring]
  exact ha.trans ((sub_le_sub (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1/10*(X/log X))) le_rfl).trans (he s hs hs'))

end MersennePrimes
