module

public import MersennePrimes.DivisorLines
public import MersennePrimes.StrictIndex
import Mathlib.Tactic

/-! A uniform count at every multiplier scale tending to infinity. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology

theorem cappedFactors_uniform {A : ℝ} (hA : 2 < A) :
    ∃ B : ℝ, 1 < B ∧ ∀ p : ℕ, p.Prime → Odd p → ∀ Y : ℝ,
      B ≤ Y/(8*p)+1 →
      ((cappedFactors p Y).card:ℝ) ≤
        4*A*((p:ℝ)/(p-1))*((Y/(8*p)+1)/log (Y/(8*p)+1)) := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 ((oneForm_uniform hA).and (eventually_gt_atTop 1))
  refine ⟨B,(hB _ le_rfl).2,fun p hp ho Y hy ↦ ?_⟩
  let y := Y/(8*p)+1
  have he (r : ℕ) : ((divisorLine p r y).card:ℝ) ≤
      A*(((8*p:ℕ):ℝ)/(8*p:ℕ).totient)*(y/log y) :=
    (hB y hy).1 _ (by have := hp.pos; omega) (1-2*(p:ℤ)*r)
  have ht : (8*p).totient = 4*(p-1) := by
    rw [Nat.totient_mul (show Nat.Coprime 8 p from ho.coprime_two_left.pow_left 3),
      Nat.totient_prime hp,show Nat.totient 8 = 4 by decide]
  have hu := Nat.cast_le (α := ℝ) |>.mpr (cappedFactors_card hp ho Y)
  rw [Nat.cast_add] at hu
  refine (hu.trans (add_le_add (he _) (he _))).trans_eq ?_
  rw [ht]
  push_cast [Nat.cast_sub hp.one_le]
  rw [div_eq_mul_inv (8*(p:ℝ)),mul_inv]
  unfold y
  ring

@[expose] def primeWidth (c x : ℝ) := (c/8)*x+1

theorem primeWidth_atTop {c : ℝ} (hc : 0 < c) : Tendsto (primeWidth c) atTop atTop := by
  have h : Tendsto (fun x : ℝ ↦ c/8*x) atTop atTop :=
    tendsto_id.const_mul_atTop (by positivity)
  exact tendsto_atTop_mono (fun x ↦ show c/8*x ≤ primeWidth c x by unfold primeWidth; linarith) h

theorem primeWidth_ratio (c : ℝ) :
    Tendsto (fun x : ℝ ↦ primeWidth c x / x) atTop (𝓝 (c/8)) := by
  have h : Tendsto (fun x : ℝ ↦ 1/x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have he := h.const_add (c/8)
  rw [add_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  unfold primeWidth
  rw [add_div,mul_div_cancel_right₀ _ hx.ne']

theorem primeWidth_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ log x / log (primeWidth c x)) atTop (𝓝 1) := by
  have he := (log_ratio_change (primeWidth_atTop hc) tendsto_id
    (primeWidth_ratio c) (by positivity)).inv₀ one_ne_zero
  simpa only [inv_one,inv_div,id_eq] using he

end MersennePrimes
