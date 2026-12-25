module

public import MersennePrimes.ChoiceUpper
import Mathlib.Tactic

/-! A uniform dimension bound from the mass in every interval from v to its square. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

@[expose] def choiceAnnulus (P : Finset ℕ) (g : ℕ → ℝ) (v z : ℝ) :=
  ∑ p ∈ P.filter (fun p : ℕ ↦ v < (p:ℝ) ∧ (p:ℝ) ≤ z), g p

theorem choiceAnnulus_step (P : Finset ℕ) (g : ℕ → ℝ) {v z : ℝ} (hv : 1 < v) (hz : v^2 ≤ z) :
    choiceAnnulus P g v z =
      choiceAnnulus P g v (v^2) + choiceAnnulus P g (v^2) z := by
  unfold choiceAnnulus
  rw [← sum_filter_add_sum_filter_not
    (s := P.filter (fun p : ℕ ↦ v < (p:ℝ) ∧ (p:ℝ) ≤ z))
    (p := fun p : ℕ ↦ (p:ℝ) ≤ v^2)]
  have hh : v < v^2 := by nlinarith
  congr 1
  · apply sum_congr _ fun _ _ ↦ rfl
    ext p
    simp only [mem_filter]
    grind
  · apply sum_congr _ fun _ _ ↦ rfl
    ext p
    simp only [mem_filter]
    grind

theorem choiceAnnulus_le {P : Finset ℕ} {g : ℕ → ℝ} {D : ℝ}
    (hd : 0 < D) (hg : ∀ p ∈ P, 0 ≤ g p)
    (hc : ∀ v : ℝ, 1 < v → choiceAnnulus P g v (v^2) ≤ D)
    {v z : ℝ} (hv : 1 < v) (hz : v ≤ z) :
    choiceAnnulus P g v z ≤ D + D/log 2 * log (log z/log v) := by
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have hz0 := zero_lt_one.trans_le (hv.le.trans hz)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (log z / log v) (by norm_num : (1:ℝ) < 2)
  induction k generalizing v with
  | zero =>
    rw [pow_zero,div_lt_iff₀ (log_pos hv),one_mul] at hk
    exact (hk.not_ge (log_le_log (zero_lt_one.trans hv) hz)).elim
  | succ k ih =>
    have hv0 := zero_lt_one.trans hv
    have hl := log_pos hv
    rcases le_total z (v^2) with h | h
    · have he : choiceAnnulus P g v z ≤ choiceAnnulus P g v (v^2) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨h1,h2',h3⟩ := mem_filter.mp hp
          exact mem_filter.mpr ⟨h1,h2',h3.trans h⟩
        exact fun p hp _ ↦ hg p (mem_filter.mp hp).1
      refine (he.trans (hc v hv)).trans (le_add_of_nonneg_right ?_)
      exact mul_nonneg (by positivity)
        (log_nonneg ((one_le_div hl).mpr (log_le_log hv0 hz)))
    · have hv' : 1 < v^2 := by nlinarith
      have hh : log z/log (v^2) = log z/log v / 2 := by rw [log_pow];push_cast;ring
      rw [pow_succ] at hk
      have hu := ih hv' h (by rw [hh]; exact (div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mpr hk)
      rw [hh,log_div (by have := log_pos (hv.trans_le hz); positivity) (by norm_num)] at hu
      rw [choiceAnnulus_step P g hv h]
      linarith only [hu,hc v hv,div_mul_cancel₀ D h2.ne']

end MersennePrimes
