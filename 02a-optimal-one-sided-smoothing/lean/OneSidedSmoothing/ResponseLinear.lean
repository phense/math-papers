module

public import OneSidedSmoothing.ResponseAttainment
public import OneSidedSmoothing.TangentSub

/-!
# Vector operations and the two terms in the response functional
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {v w p : ℝ → ℝ}

theorem jet_sub (hv : Both v) (hw : Both w) (hi : Integrable (jetWeight v))
    (hj : Integrable (jetWeight w)) : Integrable (jetWeight (v-w)) := by
  have hc := continuous_hat (hv.sub hw).l1
  refine ((hi.add hj).const_mul 2).mono'
    (by unfold jetWeight;apply Measurable.aestronglyMeasurable;fun_prop) (ae_of_all _ fun t ↦ ?_)
  simp only [jetWeight,Pi.add_apply,Real.norm_of_nonneg
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)),hat_sub hv.l1 hw.l1]
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (hat v t) (hat w t)) 2
  linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg t),
    sq_nonneg (t*(‖hat v t‖-‖hat w t‖))]

theorem jet_scale (hi : Integrable (jetWeight v)) (a : ℝ) :
    Integrable (jetWeight (amplify a v)) := by
  refine (hi.const_mul (a^2)).congr (ae_of_all _ fun t ↦ ?_)
  change a^2 * jetWeight v t = jetWeight (amplify a v) t
  unfold jetWeight
  rw [amplify_hat,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem Direction.sub (hv : Direction v) (hw : Direction w) : Direction (v-w) :=
  ⟨Tangent.sub hv.toTangent hw.toTangent,jet_sub hv.toBoth hw.toBoth hv.jet hw.jet⟩

theorem Direction.scale (hv : Direction v) (a : ℝ) : Direction (amplify a v) := by
  refine ⟨⟨⟨hv.l1.const_mul _,hv.l2.const_mul _⟩,fun x hx ↦ ?_,?_⟩,jet_scale hv.jet a⟩
  · rw [amplify,hv.off x hx,mul_zero]
  · unfold amplify
    rw [integral_const_mul,hv.zero,mul_zero]

theorem Q_nonneg (p v : ℝ → ℝ) : 0 ≤ Q p v :=
  setIntegral_nonneg measurableSet_Ioi (fun _ ht ↦ form_nonneg p v ht)

theorem ell_sub (hp : Best p) (hv : Direction v) (hw : Direction w) :
    ell p (v-w) = ell p v - ell p w := by
  unfold ell
  rw [← integral_sub (hv.forcing_integrable hp.1) (hw.forcing_integrable hp.1)]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  rw [forcing,linearTerm,hat_sub hv.l1 hw.l1,mul_sub,Complex.sub_re,mul_sub]
  rfl

theorem transverse_scale (p w : ℝ → ℝ) (a t : ℝ) :
    transverse (hat p t) (hat (amplify a w) t) = a*transverse (hat p t) (hat w t) := by
  rw [transverse,transverse,amplify_hat,mul_left_comm,Complex.im_ofReal_mul]

theorem Q_scale (p w : ℝ → ℝ) (a : ℝ) : Q p (amplify a w) = a^2*Q p w := by
  unfold Q
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  rw [form,transverse_scale,mul_pow,mul_left_comm]
  rfl

theorem ell_scale (p w : ℝ → ℝ) (a : ℝ) : ell p (amplify a w) = a*ell p w := by
  unfold ell
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  rw [forcing,linearTerm,amplify_hat,mul_left_comm,Complex.re_ofReal_mul,mul_left_comm]
  rfl

def pairing (p v w : ℝ → ℝ) := (Q p v+Q p w-Q p (v-w))/2

theorem pairing_self (p v : ℝ → ℝ) : pairing p v v = Q p v := by
  have hh : Q p 0 = 0 := by simp [Q,form,transverse,hat]
  rw [pairing,sub_self,hh]
  ring

end Response

end MathPapers.OneSidedSmoothing
