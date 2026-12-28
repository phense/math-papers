-- SPDX-License-Identifier: CC-BY-4.0
module

public import Mathlib.Combinatorics.Hindman
public import Mathlib.Topology.Algebra.Semigroup
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic

/-!
# Polynomial return times

A polynomial power of an element of a compact group has its value at zero as its
limit along every additive idempotent. A compact semigroup argument converts that
fact to bounded gaps, without a rational independence hypothesis.
-/

public section
namespace PolynomialLi
open Filter Polynomial Topology

attribute [local instance] Ultrafilter.addSemigroup

/-- Every closed integer interval of some fixed length meets the predicate. -/
@[expose] def BoundedGaps (A : ℕ → Prop) : Prop :=
  ∃ L : ℕ, ∀ m : ℕ, ∃ k : ℕ, m ≤ k ∧ k ≤ m + L ∧ A k

/-- Arbitrarily long gaps would put the complement in an additive idempotent. -/
theorem boundedGaps_of_idempotents {A : ℕ → Prop}
    (h : ∀ p : Ultrafilter ℕ, p + p = p → ∀ᶠ k in (p : Filter ℕ), A k) : BoundedGaps A := by
  by_contra hgap
  unfold BoundedGaps at hgap
  push Not at hgap
  let T (L : ℕ) : Set (Ultrafilter ℕ) :=
    {p | ∀ᶠ m in (p : Filter ℕ), ∀ k : ℕ, m ≤ k → k ≤ m + L → ¬ A k}
  have closed (L : ℕ) : IsClosed (T L) :=
    ultrafilter_isClosed_basic {m : ℕ | ∀ k : ℕ, m ≤ k → k ≤ m + L → ¬ A k}
  have ne : (⋂ L, T L).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T ?_ ?_
      (closed 0).isCompact closed
    · intro L p hp
      exact Filter.Eventually.mono hp fun m hm k hmk hk ↦ hm k hmk (by omega)
    · intro L
      obtain ⟨m, hm⟩ := hgap L
      exact ⟨pure m, mem_pure.mpr hm⟩
  have add : ∀ p ∈ ⋂ L, T L, ∀ q ∈ ⋂ L, T L, p + q ∈ ⋂ L, T L := by
    intro p _ q hq
    refine Set.mem_iInter.mpr fun L ↦ (Ultrafilter.eventually_add p q _).mpr ?_
    exact Eventually.of_forall fun a ↦ Filter.Eventually.mono (Set.mem_iInter.mp hq (L+a))
      fun b hb k hk hk' ↦ hb k (by omega) (by omega)
  obtain ⟨p, hp, he⟩ := exists_idempotent_in_compact_add_subsemigroup
    Ultrafilter.continuous_add_left _ ne (isClosed_iInter closed).isCompact add
  obtain ⟨k, hk, hbad⟩ := ((h p he).and (Set.mem_iInter.mp hp 0)).exists
  exact hbad k le_rfl le_rfl hk

private theorem tendsto_add_ultrafilter {X : Type*} [TopologicalSpace X]
    (p : Ultrafilter ℕ) {f g : ℕ → X} {x : X}
    (hi : ∀ s, Tendsto (fun t ↦ f (s+t)) (p : Filter ℕ) (𝓝 (g s)))
    (ho : Tendsto g (p : Filter ℕ) (𝓝 x)) :
    Tendsto f ((p + p : Ultrafilter ℕ) : Filter ℕ) (𝓝 x) := by
  intro U hU
  obtain ⟨V, hVU, hV, hx⟩ := mem_nhds_iff.mp hU
  apply (Ultrafilter.eventually_add p p (fun n ↦ f n ∈ U)).mpr
  filter_upwards [ho.eventually (hV.eventually_mem hx)] with s hs
  exact (hi s).eventually (mem_of_superset (hV.mem_nhds hs) hVU)

/-- The finite difference under a translation cancels the top coefficient. -/
theorem difference_degree {P : ℤ[X]} (hd : 0 < P.natDegree) (a : ℤ) :
    (taylor a P - P).natDegree < P.natDegree := by
  have hP := ne_zero_of_natDegree_gt hd
  by_cases he : taylor a P - P = 0
  · simpa [he] using hd
  rw [natDegree_lt_iff_degree_lt he, ← degree_eq_natDegree hP]
  have h := degree_sub_lt_left (degree_taylor P a) ((taylor_eq_zero a P).not.mpr hP)
    (leadingCoeff_taylor a P)
  rwa [degree_taylor] at h

/-- Evaluation at zero describes every additive idempotent limit, including for
polynomials with nonzero constant term. -/
theorem tendsto_zpow_eval_idempotent {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [IsTopologicalGroup G] (z : G)
    (p : Ultrafilter ℕ) (he : p + p = p) (P : ℤ[X]) :
    Tendsto (fun n : ℕ ↦ z ^ P.eval (n : ℤ)) (p : Filter ℕ) (𝓝 (z ^ P.eval 0)) := by
  induction P using WellFounded.induction (measure (fun Q : ℤ[X] ↦ Q.natDegree)).wf with
  | h P ih =>
    rcases Nat.eq_zero_or_pos P.natDegree with hd | hd
    · rw [eq_C_of_natDegree_eq_zero hd]
      simp only [eval_C]
      exact tendsto_const_nhds
    let f (n : ℕ) := z ^ P.eval (n : ℤ)
    let x := (p.map f).lim
    have hx : Tendsto f (p : Filter ℕ) (𝓝 x) := by
      rw [Tendsto, ← Ultrafilter.coe_map]
      exact Ultrafilter.le_nhds_lim _
    have hi (s : ℕ) : Tendsto (fun t ↦ f (s+t)) (p : Filter ℕ)
        (𝓝 (x * (f s / z ^ P.eval 0))) := by
      have h := hx.mul (ih (taylor (s : ℤ) P - P) (difference_degree hd _))
      simp only [eval_sub, taylor_eval, zero_add, zpow_sub] at h
      rw [div_eq_mul_inv]
      refine h.congr fun t ↦ ?_
      dsimp only [f]
      rw [Nat.cast_add, add_comm (s : ℤ), ← zpow_sub, ← zpow_add]
      congr 1
      ring
    have hy := tendsto_add_ultrafilter p (g := fun s ↦ x * (f s / z ^ P.eval 0)) hi
      (tendsto_const_nhds.mul (hx.div_const (z ^ P.eval 0)))
    rw [he] at hy
    have hxx : x = x * (x / z ^ P.eval 0) := tendsto_nhds_unique hx hy
    have hdiv : 1 = x / z ^ P.eval 0 := mul_left_cancel (by rw [mul_one]; exact hxx :
        x * 1 = x * (x / z ^ P.eval 0))
    have heq : x = z ^ P.eval 0 := div_eq_one.mp hdiv.symm
    rw [← heq]
    exact hx

/-- Polynomial returns to the initial value have bounded gaps. -/
theorem polynomial_returns {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [IsTopologicalGroup G] (z : G) (P : ℤ[X])
    {U : Set G} (hU : U ∈ 𝓝 (z ^ P.eval 0)) :
    BoundedGaps (fun k ↦ z ^ P.eval (k : ℤ) ∈ U) :=
  boundedGaps_of_idempotents fun p he ↦ (tendsto_zpow_eval_idempotent z p he P) hU

end PolynomialLi
