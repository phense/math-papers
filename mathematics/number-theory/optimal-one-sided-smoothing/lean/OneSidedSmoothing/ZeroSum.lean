module

public import OneSidedSmoothing.Correction

/-!
# A uniform comparison for the complete zeta zero sum with multiplicities
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

open Complex (ZetaZeroIdx zetaZeroVal zetaZeroConj UpperHalfZetaZeroIdx)

/-- The scaled spectral contribution of a single indexed zero. The
frequency parameter is 2π times the logarithmic smoothing width. -/
def fee (f : ℝ → ℝ) (h : ℝ) (i : ZetaZeroIdx) :=
  (2*π / ‖zetaZeroVal i‖) * f (h * (|(zetaZeroVal i).im| / (2*π)))

def lowerHalf : UpperHalfZetaZeroIdx ≃ {i : ZetaZeroIdx // ¬0 < (zetaZeroVal i).im} where
  toFun i := ⟨zetaZeroConj i.1,by
    rw [Complex.zetaZeroVal_zetaZeroConj,Complex.conj_im]
    exact not_lt.mpr (neg_nonpos.mpr i.2.le)⟩
  invFun i := ⟨zetaZeroConj.symm i.1,by
    have he := Complex.zetaZeroVal_zetaZeroConj (zetaZeroConj.symm i.1)
    rw [Equiv.apply_symm_apply] at he
    have hh := congrArg Complex.im he
    rw [Complex.conj_im] at hh
    have hn := (Complex.zetaZeroVal_mem_criticalStrip i.1).2.2
    linarith [lt_of_le_of_ne (le_of_not_gt i.2) hn]⟩
  left_inv i := Subtype.ext (zetaZeroConj.symm_apply_apply _)
  right_inv i := Subtype.ext (zetaZeroConj.apply_symm_apply _)

variable {f : ℝ → ℝ} {M h : ℝ}

theorem Test.hasSum (hf : Test f M) (hh : 0 < h) (hh' : h ≤ 1) :
    HasSum (fee f h) (2 * ∫ y in Ici 1, sampled f h y) := by
  let S := {i : ZetaZeroIdx | 0 < (zetaZeroVal i).im}
  let a := ∫ y in Ici 1, sampled f h y
  let F (k : ℕ) := 2*π / ‖positiveZero k‖ * f (h * (Complex.zetaZeroPosOrd k / (2*π)))
  have ht (y : ℝ) : log y * F (rank y) = sampled f h y := by
    unfold F sampled weight scaledOrdinate ordinate
    ring
  have hi : IntegrableOn (fun y ↦ log y * F (rank y)) (Ici 1) := by
    simp only [ht]; exact (hf.comparison hh hh').1
  have ha : HasSum F a := by
    simpa only [ht] using rank_sum F hi
  have hu : HasSum (fee f h ∘ (Subtype.val : S → ZetaZeroIdx)) a := by
    apply Complex.upperHalfZetaZeroEquivNat.hasSum_iff.mp
    refine ha.congr_fun (fun k ↦ ?_)
    simp only [Function.comp_apply,fee,abs_of_pos (Complex.upperHalfZetaZeroEquivNat k).2]
    rfl
  have hl : HasSum (fee f h ∘ (Subtype.val : (Sᶜ : Set ZetaZeroIdx) → ZetaZeroIdx)) a := by
    apply lowerHalf.hasSum_iff.mp
    refine hu.congr_fun (fun i ↦ ?_)
    change fee f h (zetaZeroConj i.1) = fee f h i.1
    simp [fee]
  rw [two_mul]
  exact HasSum.add_compl (s := S) hu hl

def spectral (f : ℝ → ℝ) (h : ℝ) := ∑' i, fee f h i

theorem Test.spectral_estimate (hf : Test f M) (hh : 0 < h) (hh' : h ≤ 1) :
    Summable (fee f h) ∧
    |spectral f h - 2 * (∫ y in Ici 1, model f h y) - spectralConstant| ≤
      errorConstant * M * h^((3:ℝ)⁻¹) := by
  have hs := hf.hasSum hh hh'
  rw [spectral,hs.tsum_eq]
  exact ⟨hs.summable,(hf.comparison hh hh').2⟩

end Prime

end MathPapers.OneSidedSmoothing
