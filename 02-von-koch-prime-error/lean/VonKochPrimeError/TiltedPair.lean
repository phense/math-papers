module

public import VonKochPrimeError.ScaledTests

/-!
# Placing the zeros of a two-point multiplier

The ratio of the two weights prescribes the vertical line of
invisibility. This also supplies a concrete obstruction to using
an arbitrary single average without inspecting its multiplier.
-/

@[expose] public section
open Real Set Filter Finset
open scoped Topology Classical
open MathPapers.LindelofHypothesis

namespace MathPapers.VonKochPrimeError.Masks
noncomputable section

def point : DilationMix Unit where
  shift _ := 0
  weight _ := 1
  nonneg _ := zero_le_one
  total := by simp

lemma point_value (z : ℂ) : primeMask point z = 1 := by simp [primeMask,point]

theorem point_iff_count {q J : ℕ} (hq : 1 < q) (hJ : 0 < J) {β : ℝ} (hl : 1/2 ≤ β)
    (hr : β < 1) : PassesRate point q J β ↔ CountBound β :=
  rate_iff_count hq hJ hl hr (fun z _ _ => by rw [point_value]; exact one_ne_zero)

def tilted (β d : ℝ) : DilationMix Bool where
  shift j := if j then d else 0
  weight j := (if j then 1 else exp ((1-β)*d))/(1+exp ((1-β)*d))
  nonneg j := by split <;> positivity
  total := by
    simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,← add_div]
    exact div_self (by positivity)

lemma tilt_identity (β d : ℝ) (z : ℂ) :
    (1+exp ((1-β)*d):ℂ)*primeMask (tilted β d) z =
      (exp ((1-β)*d):ℂ)*(Complex.exp (((β:ℂ)-z)*d)+1) := by
  simp only [primeMask,tilted,Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,
    Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
  push_cast
  have he : (1:ℂ)+Complex.exp ((1-β)*d) ≠ 0 := by
    have hh : ((1+exp ((1-β)*d):ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    push_cast at hh
    exact hh
  rw [mul_add (Complex.exp _) _ 1,mul_one,← Complex.exp_add,
    show ((1:ℂ)-β)*d+((β:ℂ)-z)*d = -(z-1)*d by ring]
  field_simp

theorem tilt_zero (β d : ℝ) (z : ℂ) : primeMask (tilted β d) z = 0 ↔
    Complex.exp (((β:ℂ)-z)*d) = -1 := by
  have ht := tilt_identity β d z
  have hh : (1+exp ((1-β)*d):ℂ) ≠ 0 := by
    exact_mod_cast (show 1+exp ((1-β)*d) ≠ 0 by positivity)
  have he : (exp ((1-β)*d):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [← mul_eq_zero_iff_left hh,ht,mul_eq_zero_iff_left he,add_eq_zero_iff_eq_neg]

theorem tilt_line {β d : ℝ} {z : ℂ} (h : primeMask (tilted β d) z = 0) : z.re = β := by
  have he := (tilt_zero β d z).mp h
  have hh := congrArg norm he
  rw [Complex.norm_exp,norm_neg,norm_one,Real.exp_eq_one_iff] at hh
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.sub_re,mul_eq_zero,sub_eq_zero] at hh
  rcases hh with hh|hh
  · exact hh.symm
  · norm_num [hh] at he

theorem tilt_example (β : ℝ) : primeMask (tilted β π) (β-Complex.I) = 0 := by
  rw [tilt_zero,sub_sub_cancel,mul_comm,Complex.exp_pi_mul_I]

theorem tilted_iff_count {q J : ℕ} (hq : 1 < q) (hJ : 0 < J) {β : ℝ} (hl : 1/2 ≤ β)
    (hr : β < 1) (d : ℝ) : PassesRate (tilted β d) q J β ↔ CountBound β :=
  rate_iff_count hq hJ hl hr (fun _ hz _ he => hz.ne' (tilt_line he))

end
end MathPapers.VonKochPrimeError.Masks
