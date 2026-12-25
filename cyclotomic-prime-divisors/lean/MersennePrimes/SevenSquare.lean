module

public import MersennePrimes.SevenRough
public import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-! The number of possible repeated large factors in the half predecessors. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

@[expose] def largeSquares (X : ℝ) (N : ℕ) :=
  (Ioc N ⌊X⌋₊).biUnion fun l ↦ (Ioc 0 ⌊X⌋₊).filter fun n ↦ l*l ∣ n

theorem largeSquares_cover {X : ℝ} {N n : ℕ} (hn : 0 < n) (hu : (n:ℝ) ≤ X)
    (ht : ∀ l ∈ n.primeFactors, N < l) (h : ¬Squarefree n) : n ∈ largeSquares X N := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  obtain ⟨l,hp,hd⟩ := h
  have hh : l ∣ n := (dvd_mul_right l l).trans hd
  have hm := Nat.le_floor hu
  exact mem_biUnion.mpr ⟨l,mem_Ioc.mpr ⟨ht l (Nat.mem_primeFactors.mpr ⟨hp,hh,hn.ne'⟩),
    (Nat.le_of_dvd hn hh).trans hm⟩,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn,hm⟩,hd⟩⟩

theorem largeSquares_bound {X : ℝ} (hx : 0 ≤ X) {N : ℕ} (hn : 0 < N) :
    ((largeSquares X N).card:ℝ) ≤ X/N := by
  let T := Ioc N ⌊X⌋₊
  have ht := splitCost_tail hn T fun _ hl ↦ (mem_Ioc.mp hl).1
  unfold largeSquares
  refine (Nat.cast_le (α := ℝ) |>.mpr card_biUnion_le).trans ?_
  rw [Nat.cast_sum]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left ht hx).trans_eq (by ring : X*(1/N:ℝ) = X/N))
  rw [mul_sum]
  apply sum_le_sum
  intro l hl
  have hl' : 1 < (l:ℝ) := by
    exact_mod_cast (show 1 < l by have := (mem_Ioc.mp hl).1; omega)
  have hl0 : 0 < (l:ℝ) := by linarith
  have hl1 : 0 < (l:ℝ)-1 := by linarith
  rw [Nat.Ioc_filter_dvd_card_eq_div,mul_one_div]
  refine le_trans (b := X/((l:ℝ)*l)) ?_
    (div_le_div_of_nonneg_left hx (by positivity) (by nlinarith))
  rw [le_div_iff₀ (by positivity)]
  have he := Nat.div_mul_le_self ⌊X⌋₊ (l*l)
  exact (show ((⌊X⌋₊/(l*l):ℕ):ℝ)*((l:ℝ)*l) ≤ ⌊X⌋₊ by exact_mod_cast he).trans
    (Nat.floor_le hx)

theorem largeSquares_loss {η c : ℝ} (hη : 0 < η) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop,
      ((largeSquares X ⌊X^η⌋₊).card:ℝ) ≤ c*(X/(log X)^2) := by
  have hh := (isLittleO_log_rpow_rpow_atTop 2 hη).bound (half_pos hc)
  filter_upwards [hh,(tendsto_rpow_atTop hη).eventually (eventually_ge_atTop 2),
    eventually_gt_atTop 1] with X he hl hx
  have hx0 := zero_lt_one.trans hx
  have hl0 := log_pos hx
  have hn : X^η/2 ≤ (⌊X^η⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (X^η)]
  have hn' : 0 < (⌊X^η⌋₊:ℝ) := by linarith
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),Real.rpow_two] at he
  refine (largeSquares_bound hx0.le (Nat.cast_pos.mp hn')).trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ hn' (by positivity)]
  have hh' : (log X)^2 ≤ c*⌊X^η⌋₊ := he.trans (by nlinarith [mul_le_mul_of_nonneg_left hn hc.le])
  exact (mul_le_mul_of_nonneg_left hh' hx0.le).trans_eq (by ring)

end MersennePrimes
