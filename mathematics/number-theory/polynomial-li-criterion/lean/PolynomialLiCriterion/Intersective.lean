-- SPDX-License-Identifier: CC-BY-4.0
module

public import PolynomialLiCriterion.Sampling
public import PaperLib.NumberTheory.Diophantine.IntersectivePolynomial
import Mathlib.Tactic

/-!
# Sampling at polynomials with a root modulo every integer

The difference-set characterization first supplies one orbit point in an open
neighborhood of the identity. Translating the polynomial brings this value to
time zero, where the compact group argument gives bounded gaps.
-/

public section
noncomputable section
namespace PolynomialLi
open Filter Topology Polynomial Finset
universe u

theorem BoundedGaps.symm_density {T : Set ℤ} (h : BoundedGaps (fun k : ℕ ↦ (k : ℤ) ∈ T)) :
    0 < Int.symmUpperDensity T := by
  classical
  obtain ⟨B,hB,hc⟩ := h.blocks
  rw [Int.symmUpperDensity_def]
  refine lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (2 * B + 1)) ?_
  refine le_limsup_of_frequently_le ?_ (Int.isBoundedUnder_le_symmUpperDensity T)
  refine frequently_atTop.2 fun n ↦ ?_
  let t := n+1
  let N := t * B
  have ht : 1 ≤ t := Nat.succ_pos _
  have hn : n ≤ N := by
    exact (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ hB)
  refine ⟨N,hn,?_⟩
  let S := (Icc (-(N : ℤ)) (N : ℤ)).filter (· ∈ T)
  have hc' : t ≤ S.card := by
    have hu := hc 0 N
    rw [show N = t * B from rfl, Nat.mul_div_cancel _ hB] at hu
    refine hu.trans ?_
    unfold hits
    refine card_le_card_of_injOn (fun k : ℕ ↦ (k : ℤ)) ?_ Int.ofNat_injective.injOn
    intro k hk
    obtain ⟨hk,hT⟩ := mem_filter.mp hk
    obtain ⟨_,hk⟩ := mem_Ioc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp only; omega,by dsimp only; omega⟩,hT⟩
  have hcount : 2 * N + 1 ≤ S.card * (2 * B + 1) := by
    have he : 2 * N + 1 ≤ t * (2 * B + 1) := by
      unfold N
      nlinarith
    exact he.trans (Nat.mul_le_mul_right _ hc')
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hcount

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [IsTopologicalGroup G]

/-- Every neighborhood of a value at an integer argument, even a negative
one, is visited with bounded gaps along nonnegative arguments. -/
theorem translated_returns (z : G) (P : ℤ[X]) (x : ℤ)
    {U : Set G} (hU : U ∈ 𝓝 (z ^ P.eval x)) :
    BoundedGaps (fun k : ℕ ↦ z ^ P.eval (k : ℤ) ∈ U) := by
  have h0 : U ∈ 𝓝 (z ^ (taylor x P).eval 0) := by
    rwa [taylor_eval, zero_add]
  obtain ⟨L,hL⟩ := polynomial_returns z _ h0
  refine ⟨x.natAbs + x.natAbs + L, fun m ↦ ?_⟩
  obtain ⟨k,hk,hk',hkU⟩ := hL (m+x.natAbs)
  rw [taylor_eval] at hkU
  refine ⟨((k : ℤ) + x).toNat,by omega,by omega,?_⟩
  dsimp only
  rwa [Int.toNat_of_nonneg (by omega)]

theorem intersective_returns (z : G) {P : ℤ[X]} (hp : P.IsIntersective)
    {U : Set G} (hU : U ∈ 𝓝 1) :
    BoundedGaps (fun k : ℕ ↦ z ^ P.eval (k : ℤ) ∈ U) := by
  obtain ⟨O,hOU,hO,h1⟩ := mem_nhds_iff.mp hU
  have hd : Tendsto (fun p : G × G ↦ p.1 / p.2) (𝓝 (1,1)) (𝓝 1) := by
    have hc : Continuous (fun p : G × G ↦ p.1 / p.2) := by fun_prop
    simpa using (hc.tendsto (1,1))
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_nhds_prod_iff.mp (hd (hO.mem_nhds h1))
  let T : Set ℤ := {j | z^j ∈ V ∩ W}
  have hb : BoundedGaps (fun k : ℕ ↦ (k : ℤ) ∈ T) := by
    have hn : V ∩ W ∈ 𝓝 (z ^ (X : ℤ[X]).eval 0) := by
      rw [eval_X, zpow_zero]
      exact inter_mem hV hW
    simpa only [T, Set.mem_ofPred, eval_X] using polynomial_returns z _ hn
  obtain ⟨s,hs,t,ht,⟨x,hx⟩,_⟩ := isIntersective_iff.mp hp T hb.symm_density
  have hz : z ^ P.eval x ∈ O := by
    rw [hx, zpow_sub, ← div_eq_mul_inv]
    exact hVW (show (z^s,z^t) ∈ V ×ˢ W from ⟨hs.1,ht.2⟩)
  exact translated_returns z P x (mem_of_superset (hO.mem_nhds hz) hOU)

theorem sampling_modular {P : ℤ[X]} (hd : 0 < P.natDegree) (hl : 0 < P.leadingCoeff)
    (hm : P.IsEverywhereModSolvable) : Sampling.{u} (index P) := by
  have ht := index_tendsto hd hl
  refine ⟨ht, ?_⟩
  intro α _ z hz U hU
  let v : α → Circle := fun i ↦ ⟨z i, mem_sphere_zero_iff_norm.mpr (hz i)⟩
  let F : (α → Circle) → (α → ℂ) := fun x i ↦ ↑(x i)
  have hc : Continuous F :=
    continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)
  have hn : F ⁻¹' U ∈ 𝓝 1 := hc.continuousAt hU
  refine (intersective_returns v (hm.isIntersective hd) hn).mono_eventually ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with k hk
  have he : (index P k : ℤ) = P.eval (k : ℤ) :=
    Int.toNat_of_nonneg ((index_pos_iff P k).mp hk).le
  intro h
  rw [← he, zpow_natCast] at h
  exact h

end PolynomialLi
