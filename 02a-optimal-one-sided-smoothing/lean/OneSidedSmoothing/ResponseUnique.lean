module

public import OneSidedSmoothing.ResponseEquation

/-!
# Uniqueness, exact deficit and a sharp bound on the forcing
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {v w p : ℝ → ℝ} {a b : ℝ}

theorem Attains.values (h : Attains p v) (hp : Best p) :
    Q p v = coefficient ∧ ell p v = -2*coefficient := by
  have he := h.equation hp v h.1
  rw [pairing_self] at he
  constructor <;> linarith only [he,h.2]

theorem Attains.deficit (h : Attains p v) (hp : Best p) (hw : Direction w) :
    Q p w + ell p w + coefficient = Q p (v-w) := by
  rw [(h.equation hp).gap hp h.1 hw,h.2]
  ring

theorem Attains.unique (h : Attains p v) (hp : Best p) (hw : Attains p w) :
    v =ᵐ[volume] w := by
  by_contra hn
  have hh : ¬ (v-w) =ᵐ[volume] 0 := by
    intro he
    exact hn (he.mono fun _ hx ↦ sub_eq_zero.mp hx)
  linarith only [form_positive hp (h.1.sub hw.1) hh,h.deficit hp hw.1,hw.2]

theorem solve_response (hp : Best p) :
    ∃ v, Direction v ∧ Equation p v ∧ Q p v = coefficient ∧
      (∀ w, Direction w → Equation p w → v =ᵐ[volume] w) ∧
      ∀ w, Direction w → Q p w + ell p w + coefficient = Q p (v-w) := by
  obtain ⟨v,hv⟩ := attains hp
  exact ⟨v,hv.1,hv.equation hp,(hv.values hp).1,
    fun _ hw he ↦ hv.unique hp ((equation_iff hp hw).mp he),fun _ hw ↦ hv.deficit hp hw⟩

theorem forcing_sharp (hp : Best p) (hw : Direction w) :
    (ell p w)^2 ≤ 4*coefficient*Q p w := by
  have hh (t : ℝ) : -coefficient ≤ t^2*Q p w+t*ell p w := by
    rw [← Q_scale,← ell_scale]
    exact cost_bound hp (hw.scale t)
  rcases (Q_nonneg p w).eq_or_lt with he|he
  · have hh' : ell p w = 0 := by
      by_contra hn
      have hl := hh ((-coefficient-1)/ell p w)
      rw [← he,mul_zero,zero_add,div_mul_cancel₀ _ hn] at hl
      linarith only [hl]
    simp [hh',← he]
  · have hl := hh (-ell p w/(2*Q p w))
    field_simp at hl
    linarith only [hl]

theorem coefficient_pos_of_forcing (hp : Best p) (hw : Direction w) (hne : ell p w ≠ 0) :
    0 < coefficient := by
  have h := (sq_pos_of_ne_zero hne).trans_le (forcing_sharp hp hw)
  exact pos_of_mul_pos_right (pos_of_mul_pos_left h (Q_nonneg p w)) (by norm_num)

end Response

end MathPapers.OneSidedSmoothing
