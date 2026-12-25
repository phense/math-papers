module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-! Logarithmic scales and a strict real cutoff on positive prime indices. -/

public section
noncomputable section
namespace MersennePrimes
open Real Filter Topology

@[expose] def strictIndex (x : ℝ) : ℕ := ⌈x⌉₊ - 1

theorem mem_strictIndex {p : ℕ} {x : ℝ} :
    p ∈ (strictIndex x).primesLE ↔ (p:ℝ) < x ∧ p.Prime := by
  rw [strictIndex,Nat.mem_primesLE,← Nat.lt_ceil]
  constructor
  · intro h
    have := h.2.pos
    exact ⟨by omega,h.2⟩
  · exact fun h ↦ ⟨by omega,h.2⟩

theorem strictIndex_atTop : Tendsto strictIndex atTop atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [eventually_gt_atTop (b:ℝ)] with x hx
  have := Nat.lt_ceil.mpr hx
  unfold strictIndex
  omega

theorem strictIndex_ratio : Tendsto (fun x : ℝ ↦ (strictIndex x : ℝ)/x) atTop (𝓝 1) := by
  have hl := (show Tendsto (fun x : ℝ ↦ 1/x) atTop (𝓝 0) from
    tendsto_const_nhds.div_atTop tendsto_id).const_sub 1
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have h : (strictIndex x : ℝ) + 1 = ↑⌈x⌉₊ := by
      exact_mod_cast Nat.sub_add_cancel (Nat.ceil_pos.mpr hx)
    rw [sub_le_iff_le_add,← add_div,h,one_le_div hx]
    exact Nat.le_ceil _
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have h : strictIndex x < ⌈x⌉₊ := Nat.sub_lt (Nat.ceil_pos.mpr hx) (by decide)
    exact (div_le_one hx).mpr (Nat.lt_ceil.mp h).le

theorem log_ratio_change {α : Type*} {l : Filter α} {f g : α → ℝ} {a : ℝ}
    (hf : Tendsto f l atTop) (hg : Tendsto g l atTop)
    (ht : Tendsto (fun x ↦ f x / g x) l (𝓝 a)) (ha : 0 < a) :
    Tendsto (fun x ↦ log (f x) / log (g x)) l (𝓝 1) := by
  have hh := ((ht.log ha.ne').div_atTop (tendsto_log_atTop.comp hg)).add_const 1
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [hf.eventually (eventually_gt_atTop 0),hg.eventually (eventually_gt_atTop 1)]
    with x h1 h2
  simp only [Function.comp_apply,log_div h1.ne' (by linarith : g x ≠ 0),
    sub_div,div_self (log_pos h2).ne',sub_add_cancel]

theorem strictIndex_log :
    Tendsto (fun x : ℝ ↦ log (strictIndex x) / log x) atTop (𝓝 1) :=
  log_ratio_change (tendsto_natCast_atTop_atTop.comp strictIndex_atTop)
    tendsto_id strictIndex_ratio one_pos

theorem strictIndex_loglog :
    Tendsto (fun x : ℝ ↦ log (log (strictIndex x)) / log (log x)) atTop (𝓝 1) :=
  log_ratio_change (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp strictIndex_atTop))
    tendsto_log_atTop strictIndex_log one_pos

theorem strictIndex_transfer {f g : ℕ → ℝ} {G : ℝ → ℝ} {a : ℝ}
    (hg : Tendsto g atTop atTop) (ht : Tendsto (fun n ↦ f n/g n) atTop (𝓝 a))
    (hr : Tendsto (fun x ↦ g (strictIndex x)/G x) atTop (𝓝 1)) :
    Tendsto (fun x ↦ f (strictIndex x)/G x) atTop (𝓝 a) := by
  have h := (ht.comp strictIndex_atTop).mul hr
  rw [mul_one] at h
  apply h.congr'
  filter_upwards [(hg.comp strictIndex_atTop).eventually (eventually_gt_atTop 0)] with x hx
  simp only [Function.comp_apply] at *
  rw [← mul_div_assoc,div_mul_cancel₀ _ hx.ne']

end MersennePrimes
