module

public import EulerIdonealNumbers.Criterion

/-!
# Euler's list

The kernel checks the two-coefficient search through 1848 against the explicit list.
-/

@[expose] public section

namespace MathPapers.EulerIdonealNumbers

def euler : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 21, 22, 24, 25, 28,
   30, 33, 37, 40, 42, 45, 48, 57, 58, 60, 70, 72, 78, 85, 88, 93, 102, 105,
   112, 120, 130, 133, 165, 168, 177, 190, 210, 232, 240, 253, 273, 280, 312,
   330, 345, 357, 385, 408, 462, 520, 760, 840, 1320, 1365, 1848]

theorem euler_length : euler.length = 65 := by decide
theorem euler_nodup : euler.Nodup := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem initial :
    ((List.range 1849).filter fun n ↦ 0 < n && !hasWitness n) = euler := by
  decide +kernel

theorem classification_initial {n : ℕ} (h : n ≤ 1848) :
    Idoneal n ↔ n ∈ euler := by
  rw [← initial, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', and_iff_right (by omega : n < 1849)]
  by_cases hn : 0 < n
  · rw [idoneal_iff hn, and_iff_right hn]
  · simp [Idoneal, hn]

theorem idoneal_of_mem {n : ℕ} (h : n ∈ euler) : Idoneal n := by
  have he : ∀ k ∈ euler, k ≤ 1848 := by decide +kernel
  exact (classification_initial (he n h)).mpr h

end MathPapers.EulerIdonealNumbers
