module

public import OneSidedSmoothing.ResponseLimit

/-!
# Recovery along a fixed feasible direction
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {p v q : ℝ → ℝ} {ν : Measure ℝ} {L t M : ℝ}

def changeFee (p v : ℝ → ℝ) (t : ℝ) := form p v t + forcing p v t

def trialFee (p : ℝ → ℝ) (ν : Measure ℝ) (L t : ℝ) :=
  bend p ν L t + L*(logKernel ν t - logKernel (law (smooth p)) t)

theorem Mode.log_bound (h : Mode p ν L v t) (ht : 0 < t) :
    |L*(logKernel ν t - logKernel (law (smooth p)) t)| ≤ |log t| * ‖hat v t‖ := by
  have he := congrArg norm h
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos ht,norm_mul,Complex.norm_conj,phase_norm,one_mul] at he
  have hh := abs_norm_sub_norm_le (paired p ν t) (radius p t:ℂ)
  rw [norm_paired,Complex.norm_real,Real.norm_of_nonneg
    (show 0 ≤ radius p t from norm_nonneg _),radius] at hh
  rw [logKernel,logKernel,← mul_sub,mul_left_comm,abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [kernel,kernel,← sub_div,sub_sub_sub_cancel_right,abs_mul,abs_div,abs_of_pos ht,
    ← mul_div_assoc,div_le_iff₀' ht]
  exact (mul_le_mul_of_nonneg_left hh (abs_nonneg L)).trans_eq he

def directionMajor (v : ℝ → ℝ) (t : ℝ) :=
  420*(‖hat v t‖^2 + jetWeight v t) + |log t| * ‖hat v t‖

theorem Direction.major (hv : Direction v) : IntegrableOn (directionMajor v) (Ioi 0) :=
  (((hv.hat_two.norm.integrable_sq.add hv.jet).const_mul 420).integrableOn).add hv.weighted

theorem Mode.trial_bound (h : Mode p ν L v t) (hp : Best p) (ht : 0 < t) :
    ‖trialFee p ν L t‖ ≤ directionMajor v t := by
  unfold trialFee directionMajor
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans (add_le_add ?_ (h.log_bound ht))
  rw [abs_of_nonneg (show 0 ≤ bend p ν L t from
    mul_nonneg (sq_nonneg _) (defect_nonneg _ _ ht))]
  refine (h.upper hp ht).trans ?_
  refine (mul_le_mul_of_nonneg_right (factor_bounds hp ht).2 (sq_nonneg _)).trans_eq ?_
  unfold jetWeight
  ring

theorem trial_limit {ν : ℝ → Measure ℝ} (hp : Best p) (ht : 0 < t)
    (h : ∀ᶠ L : ℝ in atTop, Mode p (ν L) L v t) :
    Tendsto (fun L ↦ trialFee p (ν L) L t) atTop (𝓝 (changeFee p v t)) := by
  have hv : Tendsto (fun _ : ℝ ↦ hat v t) atTop (𝓝 (hat v t)) := tendsto_const_nhds
  have he := first_defect_limit (w := fun _ ↦ v) hp ht tendsto_id hv h
  have hl := ((he.add_const (linearTerm p v t)).const_mul (log t))
  rw [zero_add] at hl
  have hb := bend_limit (w := fun _ ↦ v) hp ht tendsto_id hv h
  refine (hb.add hl).congr' ?_
  filter_upwards [h] with L hh
  dsimp only [id_eq,trialFee,logKernel]
  rw [← hh.split ht]
  ring

theorem trial_integral (hp : Best p) (hq : Window q) (hm : first q = first (smooth p))
    (hf : Test (amplitude (law q)) M) (L : ℝ) :
    IntegrableOn (trialFee p (law q) L) (Ioi 0) ∧
    (∫ t in Ioi 0, trialFee p (law q) L t) = L*shapeChange p L (law q) := by
  have := hq.prob
  obtain ⟨u,hu⟩ := variation_exists hq.at_first hp.1.smooth_window.at_first
    hq.finite hp.1.smooth_window.finite
  have hb : IntegrableOn (bend p (law q) L) (Ioi 0) := (hu.dual hp.1 hq.finite).1.const_mul _
  have hl := hf.log_integrable
  have hr := smooth_log_integrable hp.1
  have hh : IntegrableOn (fun t ↦ logKernel (law q) t-logKernel (law (smooth p)) t) (Ioi 0) :=
    hl.sub hr
  refine ⟨hb.add (hh.const_mul _),?_⟩
  unfold trialFee
  rw [integral_add hb (hh.const_mul _),integral_const_mul,integral_sub hl hr]
  unfold bend
  rw [integral_const_mul,← hp.interior_identity hq,hm]
  unfold shapeChange K
  ring

end Response

end MathPapers.OneSidedSmoothing
