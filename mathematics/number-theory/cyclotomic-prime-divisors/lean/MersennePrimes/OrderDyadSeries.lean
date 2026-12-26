module

public import MersennePrimes.KummerInputs
public import Mathlib.Analysis.PSeries
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! From a logarithmic saving on all dyads to convergence over prime moduli. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem orderDyad_contains {q : ℕ} (hq : q.Prime) :
    q ∈ orderDyad ((2:ℝ)^(Nat.log 2 (q-1))) := by
  have hh := hq.one_lt
  have hl := Nat.pow_log_le_self 2 (show q-1 ≠ 0 by omega)
  have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (q-1)
  rw [pow_succ'] at hu
  rw [mem_orderDyad (by positivity)]
  exact ⟨hq,by exact_mod_cast (show 2 ^ Nat.log 2 (q-1) < q by omega),
    by exact_mod_cast (show q ≤ 2*2^Nat.log 2 (q-1) by omega)⟩

theorem orderDyad_cover {f : ℕ → ℝ} (hf : ∀ q : ℕ, q.Prime → 0 ≤ f q)
    (ht : Summable (fun n : ℕ ↦ ∑ q ∈ orderDyad ((2:ℝ)^n), f q)) :
    Summable (fun q : ℕ ↦ if q.Prime then f q else 0) := by
  refine summable_of_sum_le (c := ∑' n : ℕ, ∑ q ∈ orderDyad ((2:ℝ)^n), f q) ?_ ?_
  · intro q
    simp only [Pi.zero_apply]
    split
    · exact hf q ‹_›
    · exact le_rfl
  · intro s
    let T := s.filter Nat.Prime
    let k (q : ℕ) := Nat.log 2 (q-1)
    rw [← sum_filter,← sum_fiberwise_of_maps_to (s := T) (t := T.image k)
      (g := k) (fun _ hp ↦ mem_image_of_mem _ hp)]
    have hp (n q : ℕ) (hq : q ∈ orderDyad ((2:ℝ)^n)) : 0 ≤ f q :=
      hf q ((mem_orderDyad (by positivity)).mp hq).1
    refine le_trans ?_ (ht.sum_le_tsum (T.image k) (fun n _ ↦ sum_nonneg (hp n)))
    refine sum_le_sum fun n _ ↦ sum_le_sum_of_subset_of_nonneg ?_ (fun _ h _ ↦ hp n _ h)
    intro q hq
    obtain ⟨he,hk⟩ := mem_filter.mp hq
    rw [← hk]
    exact orderDyad_contains (mem_filter.mp he).2

theorem orderDyad_summable {f : ℕ → ℝ} (hf : ∀ q : ℕ, q.Prime → 0 ≤ f q)
    {d K : ℝ} (hd : 1 < d)
    (h : ∀ᶠ X : ℝ in atTop, ∑ q ∈ orderDyad X, f q ≤ K/(log X)^d) :
    Summable (fun q : ℕ ↦ if q.Prime then f q else 0) := by
  apply orderDyad_cover hf
  have he := (Real.summable_one_div_nat_rpow.mpr hd).mul_left (K/(log 2)^d)
  apply Summable.of_norm_bounded_eventually_nat he
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually h]
    with n hn
  rw [Real.norm_of_nonneg (sum_nonneg fun q hq ↦ hf q ((mem_orderDyad (by positivity)).mp hq).1)]
  refine hn.trans_eq ?_
  rw [Real.log_pow,Real.mul_rpow (by positivity) (log_nonneg (by norm_num))]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end MersennePrimes
