-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, SmoothingResearch.RolleCount. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Contacts.Interlacing

/-!
# Factorial endpoint bounds and a linear zero count from real derivatives
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Cutoff

open Plane

variable {F : ℕ → ℝ → ℝ} {S : Finset ℝ} {A X T : ℝ} {n : ℕ}

theorem endpoint_bound (hd : ∀ i x, HasDerivAt (F i) (F (i+1) x) x)
    (hc : S.card = n) (hx : 0 ≤ X) (hs : ∀ x ∈ S, x ∈ Icc (0:ℝ) X ∧ F 0 x = 0)
    (ha : 0 ≤ A) (hu : ∀ x ∈ Icc (0:ℝ) X, F n x ≤ A) :
    F 0 X ≤ A*X^n/n.factorial := by
  induction n generalizing F X S with
  | zero => simpa using hu X (right_mem_Icc.mpr hx)
  | succ n ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hm := hs _ (S.max'_mem hne)
    obtain ⟨R,hr,_,hf⟩ := interlacing (hd 0) hne fun _ h ↦ (hs _ h).2
    refine primitive_majorized (hd 0) hm.1.1 hm.1.2 hm.2 ha ?_
    intro x h
    refine ih (F:=fun i ↦ F (i+1)) (S:=R) (fun i ↦ hd (i+1)) (by omega)
      (hm.1.1.trans h.1) ?_ (fun y hy ↦ hu y ⟨hy.1,hy.2.trans h.2⟩)
    intro y hy
    obtain ⟨h0,z,hz,hzy,hym⟩ := hf y hy
    exact ⟨⟨(hs z hz).1.1.trans hzy.le,hym.le.trans h.1⟩,h0⟩

/-- Exponentiate at the natural scale for the factorial estimate. -/
theorem factorial_index {Y : ℝ} (hy : 0 ≤ Y) (hh : 1 ≤ Y^n/n.factorial) :
    (n:ℝ) ≤ exp 1 * Y := by
  have hl := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (exp 1)^n)
  rw [mul_one,← mul_div_assoc,← mul_pow] at hl
  have hv := hl.trans (pow_div_factorial_le_exp _ (by positivity) _)
  have hg := log_le_log (by positivity) hv
  rwa [log_exp,log_pow,log_exp,mul_one] at hg

theorem zero_count (hd : ∀ i x, HasDerivAt (F i) (F (i+1) x) x)
    (hx : 0 ≤ X) (ht : 0 ≤ T) (he : 1 ≤ F 0 X)
    (hu : ∀ n : ℕ, 2 ≤ n → ∀ x ∈ Icc (0:ℝ) X, F n x ≤ T^n)
    (hs : ∀ x ∈ S, x ∈ Icc (0:ℝ) X ∧ F 0 x = 0) :
    (S.card:ℝ) ≤ 1 + exp 1*(T*X) := by
  by_cases h : 2 ≤ S.card
  · have hh := he.trans (endpoint_bound hd rfl hx hs (pow_nonneg ht _) (hu S.card h))
    rw [← mul_pow] at hh
    exact (factorial_index (mul_nonneg ht hx) hh).trans (le_add_of_nonneg_left zero_le_one)
  have hs' : S.card ≤ 1 := by omega
  exact (show (S.card:ℝ) ≤ 1 by exact_mod_cast hs').trans (le_add_of_nonneg_right (by positivity))

/-- The positive contacts are stationary. They are separate from the
derivative zeros provided by Rolle between neighboring contacts. -/
theorem stationary_count (hd : ∀ i x, HasDerivAt (F i) (F (i+1) x) x)
    (hx : 0 ≤ X) (ht : 0 ≤ T) (he : 1 ≤ F 0 X)
    (hu : ∀ n : ℕ, 2 ≤ n → ∀ x ∈ Icc (0:ℝ) X, F n x ≤ T^n)
    (hz : 0 ∈ S) (hs : ∀ x ∈ S, x ∈ Icc (0:ℝ) X ∧ F 0 x = 0)
    (hp : ∀ x ∈ S, 0 < x → F 1 x = 0) :
    2 * (S.card:ℝ) ≤ 2 + exp 1 * (T*X) := by
  by_cases h : 2 ≤ S.card
  · have hne : S.Nonempty := ⟨0,hz⟩
    have hm := hs _ (S.max'_mem hne)
    obtain ⟨R,hr,hdis,hf⟩ := interlacing (hd 0) hne fun _ h ↦ (hs _ h).2
    let V := R ∪ S.erase 0
    have hv : V.card + 1 + 1 = 2*S.card := by
      unfold V
      rw [Finset.card_union_of_disjoint (hdis.mono_right (Finset.erase_subset _ _)),
        Finset.card_erase_of_mem hz,hr]
      omega
    have hn : 2 ≤ V.card+1 := by omega
    have hh : F 0 X ≤ T^(V.card+1)*X^(V.card+1)/(V.card+1).factorial := by
      refine primitive_majorized (hd 0) hm.1.1 hm.1.2 hm.2 (pow_nonneg ht _) ?_
      intro x h
      refine endpoint_bound (F:=fun i ↦ F (i+1)) (S:=V) (fun i ↦ hd (i+1)) rfl
        (hm.1.1.trans h.1) ?_ (pow_nonneg ht _) (fun y hy ↦ hu _ hn y ⟨hy.1,hy.2.trans h.2⟩)
      intro y hy
      rcases Finset.mem_union.mp hy with hy|hy
      · obtain ⟨h0,z,hz',hzy,hym⟩ := hf y hy
        exact ⟨⟨(hs z hz').1.1.trans hzy.le,hym.le.trans h.1⟩,h0⟩
      obtain ⟨hy0,hy'⟩ := Finset.mem_erase.mp hy
      have hy1 := (hs y hy').1.1
      exact ⟨⟨hy1,(S.le_max' y hy').trans h.1⟩,hp y hy' (hy1.lt_of_ne (Ne.symm hy0))⟩
    rw [← mul_pow] at hh
    have hb := factorial_index (mul_nonneg ht hx) (he.trans hh)
    have hc : ((V.card+1:ℕ):ℝ) + 1 = 2*(S.card:ℝ) := by exact_mod_cast hv
    linarith only [hb,hc]
  have hs' : S.card ≤ 1 := by omega
  have hh : (S.card:ℝ) ≤ 1 := by exact_mod_cast hs'
  linarith only [hh,show 0 ≤ exp 1*(T*X) by positivity]

theorem zeros_finite (hd : ∀ i x, HasDerivAt (F i) (F (i+1) x) x)
    (hx : 0 ≤ X) (ht : 0 ≤ T) (he : 1 ≤ F 0 X)
    (hu : ∀ n : ℕ, 2 ≤ n → ∀ x ∈ Icc (0:ℝ) X, F n x ≤ T^n) :
    {x | x ∈ Icc (0:ℝ) X ∧ F 0 x = 0}.Finite := by
  by_contra hi
  obtain ⟨n,hn⟩ := exists_nat_gt (1+exp 1*(T*X))
  obtain ⟨S,hs,hc⟩ := Set.Infinite.exists_subset_card_eq hi n
  exact hn.not_ge (hc ▸ zero_count hd hx ht he hu (S:=S) (fun _ h ↦ hs h))

end Cutoff

end MathPapers.FiniteBandFourierOptimization
