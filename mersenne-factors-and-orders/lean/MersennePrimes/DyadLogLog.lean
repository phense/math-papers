module

public import MersennePrimes.DyadGlobal
import Mathlib.Tactic

/-! Globalize dyadic estimates with a nonnegative real power of the iterated logarithm. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem dyad_loglog_global {F : ℝ → ℝ} (hf : ∀ X, 1 < X → 0 ≤ F X ∧ F X ≤ X)
    {k b K : ℝ} (hk : 0 ≤ k) (hK : 0 < K) (h : ∀ᶠ X : ℝ in atTop,
      F (2*X) ≤ F X + K*(X/(log X)^b)*(log (log X))^k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      F X ≤ C*(X/(log X)^b)*(log (log X))^k := by
  let G (X : ℝ) := F X/max 1 ((log (log X))^k)
  have he (X : ℝ) (hx : 1 < X) : G X ≤ X :=
    (div_le_self (hf X hx).1 (le_max_left _ _)).trans (hf X hx).2
  have ht : ∀ᶠ X : ℝ in atTop, 1 ≤ log (log X) :=
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop 1)
  have hw : ∀ᶠ X : ℝ in atTop, G (2*X) ≤ G X + K*(X/(log X)^b) := by
    filter_upwards [h,ht,eventually_gt_atTop 1] with X hc hl hx
    have hx0 := zero_lt_one.trans hx
    have hl0 : 0 < log (log X) := zero_lt_one.trans_le hl
    have hh := Real.rpow_le_rpow hl0.le
      (log_le_log (log_pos hx) (log_le_log hx0 (show X ≤ 2*X by linarith))) hk
    have hu := one_le_rpow hl hk
    unfold G
    rw [max_eq_right (hu.trans hh),max_eq_right hu]
    refine (div_le_div_of_nonneg_left (hf (2*X) (by linarith)).1 (by positivity) hh).trans ?_
    rw [div_le_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
    exact hc
  obtain ⟨C,hC,hc⟩ := dyad_real_global he hK hw
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,ht] with X hx hl
  have hl0 : 0 < log (log X) := zero_lt_one.trans_le hl
  unfold G at hx
  rw [max_eq_right (one_le_rpow hl hk),div_le_iff₀ (by positivity)] at hx
  exact hx

@[expose] def primeFilteredCount (P : ℕ → Prop) [DecidablePred P] (X : ℝ) :=
  (((Nat.primesLE ⌊X⌋₊).filter P).card:ℝ)

theorem primeFilteredCount_bounds (P : ℕ → Prop) [DecidablePred P] {X : ℝ} (hx : 1 < X) :
    0 ≤ primeFilteredCount P X ∧ primeFilteredCount P X ≤ X := by
  have he : (Nat.primesLE ⌊X⌋₊).filter P ⊆ Icc 1 ⌊X⌋₊ := by
    intro q hq
    obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp (mem_filter.mp hq).1
    exact mem_Icc.mpr ⟨hp.one_le,hl⟩
  have hh := card_le_card he
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
  exact ⟨Nat.cast_nonneg _,(Nat.le_floor_iff (by linarith : 0 ≤ X)).mp hh⟩

theorem primeFilteredCount_step (P : ℕ → Prop) [DecidablePred P] (X : ℝ) :
    primeFilteredCount P (2*X) ≤ primeFilteredCount P X + (((orderDyad X).filter P).card:ℝ) := by
  let T (Y : ℝ) := (Nat.primesLE ⌊Y⌋₊).filter P
  have he : T (2*X) ⊆ T X ∪ (orderDyad X).filter P := by
    intro q hq
    obtain ⟨hp,hq'⟩ := mem_filter.mp hq
    by_cases h : X < q
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hp,h⟩,hq'⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨Nat.le_floor (le_of_not_gt h),(Nat.mem_primesLE.mp hp).2⟩,hq'⟩)
  unfold primeFilteredCount
  exact_mod_cast (card_le_card he).trans (card_union_le _ _)

end MersennePrimes
