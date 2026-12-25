module

public import MersennePrimes.LogCutoffSplit
import Mathlib.Tactic

/-! A cubic congruence absorbs all sufficiently high powers of a test prime in the order. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

@[expose] def cutoffCubes (X : ℝ) :=
  (cutoffPrimes X).biUnion fun l ↦
    (((Ioc 0 ⌊2*X⌋₊).filter fun n ↦ l^3 ∣ n).image Nat.succ)

theorem cutoffCubes_cover {X : ℝ} (hx : 1 < X) {l q : ℕ} (hl : l ∈ cutoffPrimes X)
    (hq : q ∈ orderDyad X) (hd : l^3 ∣ q-1) : q ∈ cutoffCubes X := by
  obtain ⟨hp,_,hu⟩ := (mem_orderDyad (zero_le_one.trans hx.le)).mp hq
  have hh := hp.one_lt
  exact mem_biUnion.mpr ⟨l,hl,mem_image.mpr ⟨q-1,mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨by omega,(Nat.sub_le _ _).trans (Nat.le_floor hu)⟩,hd⟩,by omega⟩⟩

theorem cutoffCubes_factor {X : ℝ} (hx : 1 < X) {l : ℕ} (hl : l ∈ cutoffPrimes X) :
    ((((Ioc 0 ⌊2*X⌋₊).filter fun n ↦ l^3 ∣ n).image Nat.succ).card:ℝ) ≤
      X/((l:ℝ)*(l-1:ℝ)*log X) := by
  obtain ⟨hp,hl',_⟩ := (mem_cutoffPrimes hx).mp hl
  have hl1 : 1 < (l:ℝ) := by exact_mod_cast hp.one_lt
  have hl0 := zero_lt_one.trans hl1
  have hl2 := sub_pos.mpr hl1
  have hx0 := zero_lt_one.trans hx
  have hx1 := log_pos hx
  refine ((Nat.cast_le (α := ℝ)).mpr card_image_le).trans ?_
  rw [Nat.Ioc_filter_dvd_card_eq_div]
  refine le_trans (b := 2*X/(l:ℝ)^3) ?_ ?_
  · rw [le_div_iff₀ (by positivity)]
    exact (show ((⌊2*X⌋₊/l^3:ℕ):ℝ)*(l:ℝ)^3 ≤ ⌊2*X⌋₊ by
      exact_mod_cast Nat.div_mul_le_self ⌊2*X⌋₊ (l^3)).trans (Nat.floor_le (by positivity))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he : ((l:ℝ)-1)*(2*log X) ≤ (l:ℝ)*l :=
    mul_le_mul (by linarith) hl'.le (by positivity) hl0.le
  exact le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ X*l)).trans_eq (by ring))

theorem cutoffCubes_bound :
    ∀ᶠ X : ℝ in atTop, ((cutoffCubes X).card:ℝ) ≤ X/(log X)^2 := by
  filter_upwards [cutoffPrimes_main,eventually_gt_atTop 1] with X he hx
  unfold cutoffCubes
  refine (Nat.cast_le (α := ℝ) |>.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  exact (sum_le_sum fun _ hl ↦ cutoffCubes_factor hx hl).trans he

end MersennePrimes
