module

public import OneSidedSmoothing.GreenPrimitive

/-!
# Integer boundary terms and their annihilation by continuous tests
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Entire

open Regularity Response

abbrev Spectrum := ℝ → ℂ

def atom (k : ℤ) (c : ℝ) : Spectrum := fun t ↦ wave t k * c

/-- Fourier transforms of finite real measures supported on finitely many integers. -/
inductive Boundary : Spectrum → Prop
  | point (k : ℤ) (c : ℝ) : Boundary (atom k c)
  | add {A B} : Boundary A → Boundary B → Boundary (A+B)

variable {A B : Spectrum}

theorem Boundary.zero : Boundary 0 := by
  convert Boundary.point 0 0 using 1
  funext t
  simp [atom]

theorem Boundary.const (c : ℝ) : Boundary (fun _ ↦ (c:ℂ)) := by
  convert Boundary.point 0 c using 1
  funext t
  simp [atom]

theorem Boundary.mul (ha : Boundary A) (hb : Boundary B) : Boundary (A*B) := by
  induction ha with
  | add _ _ h g => rw [add_mul]; exact h.add g
  | point k c =>
    induction hb with
    | add _ _ h g => rw [mul_add]; exact h.add g
    | point l d =>
      convert Boundary.point (k+l) (c*d) using 1
      funext t
      simp only [atom,Pi.mul_apply,Int.cast_add,wave_add,Complex.ofReal_mul]
      ring

theorem Boundary.sub (ha : Boundary A) (hb : Boundary B) : Boundary (A-B) := by
  rw [sub_eq_add_neg]
  refine ha.add ?_
  convert (Boundary.const (-1)).mul hb using 1
  funext t
  simp

theorem Boundary.reflect (ha : Boundary A) : Boundary (fun t ↦ conj (A t)) := by
  induction ha with
  | point k c =>
    convert Boundary.point (-k) c using 1
    funext t
    simp [atom,wave_conj,wave_flip]
  | add _ _ h g =>
    convert h.add g using 1
    funext t
    simp

theorem Boundary.continuous (ha : Boundary A) : Continuous A := by
  induction ha with
  | point k c => unfold atom wave; fun_prop
  | add _ _ h g => exact h.add g

theorem Boundary.pair (ha : Boundary A) {f : ℝ → ℝ} (hf : Integrable f)
    (hi : Integrable (hat f)) (hc : Continuous f) (hz : ∀ k : ℤ, f k = 0) :
    Integrable (fun t ↦ (A t * conj (hat f t)).re) ∧
      (∫ t, (A t * conj (hat f t)).re) = 0 := by
  induction ha with
  | add _ _ h g =>
    simp only [Pi.add_apply,add_mul,Complex.add_re]
    exact ⟨h.1.add g.1,by rw [integral_add h.1 g.1,h.2,g.2,add_zero]⟩
  | point k c =>
    have hh : Integrable (fun t ↦ wave (-t) k * hat f t) :=
      hi.norm.mono' (by have := continuous_hat hf; unfold wave; fun_prop)
        (ae_of_all _ fun t ↦ by simp)
    have he (t : ℝ) :
        (atom k c t * conj (hat f t)).re = c*(wave (-t) k * hat f t).re := by
      rw [atom,mul_right_comm,Complex.re_mul_ofReal,mul_comm,← Complex.conj_re
        (wave t k * conj (hat f t)),map_mul,wave_conj,starRingEnd_self_apply]
    have hn := back_hat hf hi (hc.continuousAt (x := (k:ℝ)))
    rw [hz,back,div_eq_zero_iff] at hn
    simp only [he]
    exact ⟨hh.re.const_mul c,by
      rw [integral_const_mul,show (∫ t, (wave (-t) k * hat f t).re) = 0 from
        (integral_re hh).trans (hn.resolve_right (by positivity)),mul_zero]⟩

end Entire

end MathPapers.OneSidedSmoothing
