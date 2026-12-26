module

public import OneSidedSmoothing.ResponseLinear

/-!
# Polarization and the normal equation for the optimal response
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {v w p : ℝ → ℝ} {a b : ℝ}

def mixed (p v w : ℝ → ℝ) (t : ℝ) :=
  factor p t * transverse (hat p t) (hat v t) * transverse (hat p t) (hat w t)

theorem transverse_sub (p : ℝ → ℝ) (hv : Direction v) (hw : Direction w) (t : ℝ) :
    transverse (hat p t) (hat (v-w) t) =
      transverse (hat p t) (hat v t) - transverse (hat p t) (hat w t) := by
  rw [transverse,hat_sub hv.l1 hw.l1,mul_sub,Complex.sub_im]
  rfl

theorem mixed_integral (hp : Best p) (hv : Direction v) (hw : Direction w) :
    IntegrableOn (mixed p v w) (Ioi 0) ∧ (∫ t in Ioi 0, mixed p v w t) = pairing p v w := by
  have he : mixed p v w = fun t ↦ (form p v t + form p w t - form p (v-w) t)/2 := by
    funext t
    unfold mixed form
    rw [transverse_sub p hv hw]
    ring
  have hi := hv.finite hp
  have hj := hw.finite hp
  have hk := (hv.sub hw).finite hp
  rw [he]
  refine ⟨((hi.add hj).sub hk).div_const _,?_⟩
  have hl : IntegrableOn (fun t ↦ form p v t + form p w t) (Ioi 0) := hi.add hj
  rw [integral_div,integral_sub hl hk,integral_add hi hj]
  rfl

theorem Q_sub (hp : Best p) (hv : Direction v) (hw : Direction w) (a : ℝ) :
    Q p (v-amplify a w) = Q p v - 2*a*pairing p v w + a^2*Q p w := by
  obtain ⟨hi,he⟩ := mixed_integral hp hv hw
  have hj : IntegrableOn (fun t ↦ form p v t-2*a*mixed p v w t) (Ioi 0) :=
    (hv.finite hp).sub (hi.const_mul _)
  unfold Q
  rw [← he,← integral_const_mul,← integral_sub (hv.finite hp) (hi.const_mul (2*a)),
    ← integral_const_mul,← integral_add hj ((hw.finite hp).const_mul (a^2))]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only [form,mixed]
  rw [transverse_sub p hv (hw.scale a),transverse_scale]
  ring

theorem zero_linear (ha : 0 ≤ a) (h : ∀ t : ℝ, b*t ≤ t^2*a) : b = 0 := by
  have hh := h (b/(2*(a+1)))
  field_simp at hh
  by_contra hb
  have hs := sq_pos_of_ne_zero hb
  linarith only [hh,hs,mul_nonneg ha hs.le]

def Equation (p v : ℝ → ℝ) := ∀ w, Direction w → 2*pairing p v w = -ell p w

theorem Attains.equation (h : Attains p v) (hp : Best p) : Equation p v := by
  intro w hw
  rw [eq_neg_iff_add_eq_zero]
  refine zero_linear (Q_nonneg p w) fun a ↦ ?_
  have hi := (attains_iff hp h.1).mp h _ (h.1.sub (hw.scale a))
  rw [Q_sub hp h.1 hw,ell_sub hp h.1 (hw.scale a),ell_scale] at hi
  linarith only [hi]

theorem Equation.gap (h : Equation p v) (hp : Best p) (hv : Direction v) (hw : Direction w) :
    Q p w + ell p w = Q p v + ell p v + Q p (v-w) := by
  have he := h (v-w) (hv.sub hw)
  rw [ell_sub hp hv hw] at he
  unfold pairing at he
  rw [sub_sub_cancel] at he
  linarith only [he]

theorem equation_iff (hp : Best p) (hv : Direction v) :
    Equation p v ↔ Attains p v := by
  refine ⟨fun h ↦ (attains_iff hp hv).mpr fun w hw ↦ ?_,fun h ↦ h.equation hp⟩
  rw [h.gap hp hv hw]
  exact le_add_of_nonneg_right (Q_nonneg _ _)

end Response

end MathPapers.OneSidedSmoothing
