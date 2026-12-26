module

public import OneSidedSmoothing.ResponseForcing

/-!
# Upper and lower bounds for the response form
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {p v : ℝ → ℝ}

def sobolev (v : ℝ → ℝ) := squareMass v + ∫ t, jetWeight v t

theorem form_upper (hp : Best p) (hv : Direction v) : Q p v ≤ 1680*sobolev v := by
  have hi := hv.hat_two.norm.integrable_sq.integrableOn (s := Ioi 0)
  have hj := hv.jet.integrableOn (s := Ioi 0)
  have ht := setIntegral_mono_on (hv.finite hp) ((hi.add hj).const_mul 420)
    measurableSet_Ioi (fun _ h ↦ form_bound hp v h)
  rw [integral_const_mul,integral_add' hi hj,hv.hat_half] at ht
  have hn : ∀ t, 0 ≤ jetWeight v t := fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hh := integral_even_half hv.jet (fun t ↦ by simp [jetWeight,hat_neg])
  unfold sobolev Q
  linarith only [ht,hh,integral_nonneg (f := jetWeight v) (μ := volume) hn,
    mul_le_mul_of_nonneg_right pi_lt_four.le (squareMass_nonneg v)]

theorem form_lower (hp : Best p) :
    ∃ B : ℝ, 0 < B ∧ ∀ {v : ℝ → ℝ}, Direction v → sobolev v ≤ B*Q p v := by
  obtain ⟨C,hC,h⟩ := Regularity.fourier_decay hp
  refine ⟨4480+(1+32*C^2*π)*2000000000000000,by positivity,?_⟩
  intro v hv
  obtain ⟨hi,hl⟩ := sine_integral hp hv.toBoth (hv.finite hp) h
  have hh := (sine_derivative hv.toBoth
    (fun x hx ↦ hv.off x (fun h ↦ hx.not_gt h.1)) hi).2
  unfold sobolev
  linarith only [hh,hl,mul_le_mul_of_nonneg_left (mass_coercive hp hv)
    (by positivity : 0 ≤ 1+32*C^2*π)]

theorem form_positive (hp : Best p) (hv : Direction v) (hne : ¬ v =ᵐ[volume] 0) :
    0 < Q p v := by
  have hs : 0 < squareMass v := by
    refine lt_of_le_of_ne (squareMass_nonneg v) ?_
    intro h
    have hh := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg (v x))
      hv.l2.integrable_sq).mp h.symm
    exact hne (hh.mono fun _ hx ↦ sq_eq_zero_iff.mp hx)
  linarith only [hs,mass_coercive hp hv]

end Response

end MathPapers.OneSidedSmoothing
