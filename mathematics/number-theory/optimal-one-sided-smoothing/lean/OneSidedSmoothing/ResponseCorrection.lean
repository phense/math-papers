module

public import OneSidedSmoothing.ResponseEnvelope

/-!
# The integral cost of correcting the lower envelope
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {p v : ℝ → ℝ} {M t ε : ℝ}

/-- The correction involving the original fee will cancel in the limit. -/
theorem Sample.corrected_integral (s : Sample p) (hp : Best p) (hM : s.L^2*s.delta ≤ M)
    (he : 0 < ε) : IntegrableOn (s.corrected ε) (Ioi 0) ∧
    (∫ t in Ioi 0, s.corrected ε t) ≤
      s.score + ε*(π*(50000000000*M)) + 2/ε*J s.ν := by
  obtain ⟨hb,hb'⟩ := s.bend_bound hp
  obtain ⟨hr,hr'⟩ := rebate_integral s.varies s.logs (smooth_log_integrable hp.1)
  have hi := hr.const_mul s.L
  have hj := s.both.hat_two.norm.integrable_sq.integrableOn (s := Ioi 0)
  have hk := Integrable.const_mul s.finite (2/ε)
  have hx := hj.const_mul ε
  have hf : IntegrableOn (fun t ↦ bend p s.ν s.L t -
      s.L * logRebate s.ν (law (smooth p)) s.u t) (Ioi 0) := hb.sub hi
  have hg : IntegrableOn (fun t ↦ bend p s.ν s.L t -
      s.L * logRebate s.ν (law (smooth p)) s.u t + ε*‖hat s.signal t‖^2) (Ioi 0) :=
    hf.add hx
  refine ⟨hg.add hk,?_⟩
  unfold corrected
  rw [integral_add hg hk,integral_add hf hx,integral_sub hb hi,integral_const_mul,
    integral_const_mul,integral_const_mul,hr',s.both.hat_half]
  have hm : squareMass s.signal ≤ 50000000000*M :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans (s.mass hp hM)
  refine add_le_add_left ?_ _
  unfold delta at hb'
  unfold score shapeChange
  linarith only [hb',mul_le_mul_of_nonneg_left hm (mul_nonneg he.le pi_pos.le)]

def limitKernel (p v : ℝ → ℝ) (ε t : ℝ) :=
  form p v t - adjusted p v t + ε*‖hat v t‖^2 + 2/ε*kernel (law (smooth p)) t

theorem limit_measurable (hp : Window p) (hv : Direction v) (ε : ℝ) :
    Measurable (limitKernel p v ε) := by
  have hc := continuous_hat hv.l1
  have hc' := continuous_hat hp.l1
  have hf := form_measurable hp hv.toBoth
  have := hp.smooth_window.at_first.1
  have hk := kernel_measurable (law (smooth p))
  unfold limitKernel adjusted forcing linearTerm
  fun_prop

theorem limit_integral (hp : Best p) (hv : Direction v) (ε : ℝ) :
    (∫ t in Ioi 0, limitKernel p v ε t) =
      Q p v + ell p v + ε*(π*squareMass v) + 2/ε*J (law (smooth p)) := by
  have hi := hv.finite hp
  obtain ⟨hj,he⟩ := hv.cancellation hp.1
  have hk := hv.hat_two.norm.integrable_sq.integrableOn (s := Ioi 0)
  have he' := hk.const_mul ε
  have hl := Integrable.const_mul hp.1.smooth_window.finite (2/ε)
  have hf : IntegrableOn (fun t ↦ form p v t - adjusted p v t) (Ioi 0) := hi.sub hj
  have hg : IntegrableOn (fun t ↦ form p v t - adjusted p v t + ε*‖hat v t‖^2)
      (Ioi 0) := hf.add he'
  unfold limitKernel
  rw [integral_add hg hl,integral_add hf he',integral_sub hi hj,integral_const_mul,
    integral_const_mul,he,hv.toBoth.hat_half,sub_neg_eq_add]
  rfl

theorem corrected_limit {s : ℕ → Sample p} (hp : Best p) (ht : 0 < t)
    (hL : Tendsto (fun n ↦ (s n).L) atTop atTop)
    (hv : Tendsto (fun n ↦ hat (s n).signal t) atTop (𝓝 (hat v t))) (ε : ℝ) :
    Tendsto (fun n ↦ (s n).corrected ε t) atTop (𝓝 (limitKernel p v ε t)) := by
  have hh := Eventually.of_forall (f := atTop) fun n ↦ (s n).mode hp.1 ht
  exact (((bend_limit hp ht hL hv hh).sub (rebate_limit hp ht hL hv)).add
    ((hv.norm.pow 2).const_mul ε)).add ((fee_limit hL hv hh).const_mul (2/ε))

end Response

end MathPapers.OneSidedSmoothing
