-- SPDX-License-Identifier: CC-BY-4.0
-- Adapted from Peter Hense, OneSidedSmoothing.CausalResidue. See PROVENANCE.md.
module

public import FiniteBandFourierOptimization.Foundation.MultiplierOrder

/-!
# Positive inverse transforms and the contribution from the constant coefficients
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.FiniteBandFourierOptimization

namespace Causal

def residue (Z : ℝ → ℂ) (t : ℝ) := Cubic.remainder (Z t) (phase (Z t))
def total (Z : ℝ → ℂ) := ∫ t, energy (Z t)
def charge (Z : ℝ → ℂ) := ∫ t, slope (Z t) (Z t)

variable {Z : ℝ → ℂ} {b : ℝ}

theorem Positive.half {F : ℝ → ℂ} {d : Prop} (hf : Positive F d) :
    Positive (fun t ↦ F t/2) d ∧
    ∀ x, back (fun t ↦ F t/2) x = back F x/2 := by
  have he (z : ℂ) : z/2 = (1/2:ℝ) • z := by rw [Complex.real_smul];push_cast;ring
  simp only [he]
  refine ⟨hf.smul (by norm_num),fun x ↦ ?_⟩
  rw [back_smul];ring

theorem Input.supplement_pos (h : Input Z b) (hb : b < 1) :
    Positive (fun t ↦ supplement (Z t)) True := by
  simp only [supplement,mul_comm _ (factor _)]
  exact h.keeps.root_factor hb h.bound (h.child_square hb).1

theorem Input.refund_pos (h : Input Z b) (hb : b < 1) :
    Positive (fun t ↦ refund (Z t)) True :=
  (h.child_square hb).1.half.1.add (h.supplement_pos hb)

theorem Input.center_pos (h : Input Z b) (hb : b < 1) :
    Positive (fun t ↦ center (Z t)) False ∧
    ∀ x, back (fun t ↦ Z t^2) x / 8 + back (fun t ↦ child (Z t)*conj (child (Z t))) x ≤
      back (fun t ↦ center (Z t)) x := by
  have hs := (h.child_square hb).1.half
  have hn := (h.child_norm hb).1
  have hf := h.keeps.root_factor hb h.bound
  have hg := hf.reflected hn
  have ht : Keeps (fun t ↦ factor (Z t) - ((1:ℝ):ℂ)) := by
    rw [Complex.ofReal_one];exact h.keeps.factor_tail hb h.bound
  have he (z : ℂ) : center z =
      child z^2/2 + conj (factor z)*(child z * conj (child z)) := by unfold center;ring
  simp only [he]
  refine ⟨hs.1.forget.add hg,fun x ↦ ?_⟩
  rw [back_add hs.1.l1 hg.l1,hs.2 x]
  linarith only [(h.child_square hb).2 x,hn.gain_reflected hf ht x]

theorem Input.residue_int (h : Input Z b) (hb : b < 1) : Integrable (residue Z) := by
  have he : residue Z = (fun t ↦ center (Z t)) - fun t ↦ conj (refund (Z t)) := by
    funext t
    rw [Pi.sub_apply,← centered (h.lt hb t),add_sub_cancel_right]
    rfl
  rw [he]
  exact (h.center_pos hb).1.l1.sub (h.refund_pos hb).reflect.l1

theorem Input.delete_reflection (h : Input Z b) (hb : b < 1) (x : ℝ) :
    back (residue Z) x + back (fun t ↦ refund (Z t)) (-x) =
      back (fun t ↦ center (Z t)) x := by
  rw [← back_conj,← back_add (h.residue_int hb) (h.refund_pos hb).reflect.l1]
  simp only [residue,centered (h.lt hb _)]

theorem Input.lower (h : Input Z b) (hb : b < 1) {x : ℝ} (hx : 0 ≤ x) :
    back (fun t ↦ Z t^2) x / 8 + back (fun t ↦ Z t*conj (Z t)) x / 4 ≤
      back (residue Z) x := by
  have he := h.delete_reflection hb x
  rw [(h.refund_pos hb).left trivial _ (neg_nonpos.mpr hx),add_zero] at he
  rw [he]
  exact (add_le_add le_rfl ((h.child_norm hb).2 x)).trans ((h.center_pos hb).2 x)

end Causal

end MathPapers.FiniteBandFourierOptimization
