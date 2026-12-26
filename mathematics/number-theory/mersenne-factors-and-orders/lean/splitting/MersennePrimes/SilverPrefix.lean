module

public import MersennePrimes.SilverDyad
import Mathlib.Tactic

/-! Convert dyadic bounds to a logarithmic prefix estimate without replacing the prime weights. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

variable {n m k a b d p q r i j l N R K X L M Z e Q B v Y : ℕ} {S T P U V : Finset ℕ}
variable {c h t u s z D w A δ x y ε β : ℝ} {f g : ℕ → ℝ} {F : ℝ → ℝ}

theorem silverSplit (N : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ N.primesLE, f p) - ∑ p ∈ (N/2).primesLE, f p =
      ∑ p ∈ orderDyad (N/2:ℝ), f p := by
  rw [← sum_sdiff_eq_sub (Nat.primesLE_mono (Nat.div_le_self N 2))]
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  have he : p ≤ N/2 ↔ (p:ℝ) ≤ N/2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num),le_div_iff₀ (by norm_num)]
    norm_cast
  rw [Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE,(mem_orderDyad (by positivity)),
    he,show 2*((N:ℝ)/2) = N by ring,← Nat.cast_le (α := ℝ)
      (m := p) (n := N)]
  simp only [← not_le]
  tauto

theorem silverPrefix (hf : ∀ p : ℕ, 0 ≤ f p) (hA : 0 < A)
    (hs : ∀ᶠ x : ℝ in atTop, (∑ p ∈ orderDyad x, f p) ≤ A) :
    ∀ᶠ N : ℕ in atTop, (∑ p ∈ N.primesLE, f p) ≤ 2*A/log 2 * log N := by
  have hx : Tendsto (fun n : ℕ => (n:ℝ)/2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  obtain ⟨K,hK⟩ := eventually_atTop.mp ((hx.eventually hs).and (eventually_ge_atTop 2))
  let C := ∑ p ∈ K.primesLE, f p
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have he (N : ℕ) : (∑ p ∈ N.primesLE, f p) ≤ C + A/log 2 * log N := by
    induction N using Nat.strong_induction_on
    rename_i N ih
    by_cases hn : N < K
    · have hb : (∑ p ∈ N.primesLE, f p) ≤ C :=
        sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono hn.le) (fun p _ _ => hf p)
      exact hb.trans (le_add_of_nonneg_right
        (mul_nonneg (by positivity) (log_natCast_nonneg N)))
    obtain ⟨hu,hN⟩ := hK N (le_of_not_gt hn)
    rw [← silverSplit] at hu
    have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hd : (0:ℝ) < ↑(N/2:ℕ) := by exact_mod_cast (show 0 < N/2 by omega)
    have hc : ((N/2:ℕ):ℝ) ≤ (N:ℝ)/2 := by exact_mod_cast
      (Nat.cast_div_le (α := ℝ) (m := N) (n := 2))
    have hh := log_le_log hd hc
    rw [log_div hp.ne' (by norm_num)] at hh
    have hi := ih (N/2) (by omega)
    have hm := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ A/log 2)
    have ha := div_mul_cancel₀ A hl.ne'
    linarith
  have ht := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [ht.eventually (eventually_ge_atTop (C/(A/log 2)))] with N hN
  have hu : C ≤ log N * (A/log 2) := (div_le_iff₀ (by positivity)).mp hN
  rw [mul_div_assoc]
  linarith [he N]

end MersennePrimes
