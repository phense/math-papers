module

public import OneSidedSmoothing.ResponseCompact

/-!
# A lower envelope for the corrected second variation
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {p v : ℝ → ℝ} {M t ε : ℝ}

def majorant (p : ℝ → ℝ) (M ε t : ℝ) :=
  if t ≤ 1 then (2+2*(log 1-log t))*√(50000000000*M) + 2/ε*first (smooth p)
  else logPhase p t ^ 2/ε

theorem majorant_integrable (hp : Best p) (M ε : ℝ) :
    IntegrableOn (majorant p M ε) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,integrableOn_union]
  constructor
  · have hc (z : ℝ) : IntegrableOn (fun _ ↦ z) (Ioc (0:ℝ) 1) :=
      integrableOn_const (by rw [Real.volume_Ioc];finiteness)
    have h := (hc 2).add ((log_band zero_lt_one).1.const_mul 2)
    refine ((h.mul_const (√(50000000000*M))).add (hc (2/ε*first (smooth p)))).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [majorant,ite_eq_left ht.2,Pi.add_apply]
  · refine ((logPhase_integrable hp).div_const ε).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [majorant,ite_eq_right (mem_Ioi.mp ht).not_ge]

def Sample.corrected (s : Sample p) (ε t : ℝ) :=
  bend p s.ν s.L t - s.L * logRebate s.ν (law (smooth p)) s.u t +
    ε*‖hat s.signal t‖^2 + 2/ε*kernel s.ν t

theorem Sample.low_bound (s : Sample p) (hp : Best p) (hM : s.L^2*s.delta ≤ M)
    (he : 0 < ε) (ht : t ∈ Ioc (0:ℝ) 1) :
    -majorant p M ε t ≤ s.corrected ε t := by
  have hh := rebate_near s.varies s.lawAt hp.1.smooth_window.at_first ht
  have hm : s.L*tailDistance s.ν (law (smooth p)) ≤ √(50000000000*M) :=
    le_sqrt_of_sq_le ((le_add_of_nonneg_right (squareMass_nonneg s.signal)).trans (s.mass hp hM))
  have hk : -first (smooth p) ≤ kernel s.ν t := by
    have hc := (abs_norm_sub_norm_le (charFun s.ν t) 1).trans (s.lawAt.chord t)
    rw [abs_of_pos ht.1,norm_one] at hc
    rw [kernel,ite_eq_left ht.2,le_div_iff₀ ht.1]
    linarith only [(abs_le.mp hc).1]
  have h₀ : 0 ≤ 2+2*(log 1-log t) := by linarith only [log_le_log ht.1 ht.2]
  rw [majorant,ite_eq_left ht.2,corrected,bend]
  linarith only [mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 2/ε),
    mul_le_mul_of_nonneg_left hh s.pos.le,mul_le_mul_of_nonneg_left hm h₀,
    mul_nonneg (sq_nonneg s.L) (defect_nonneg p s.ν ht.1),
    mul_nonneg he.le (sq_nonneg ‖hat s.signal t‖)]

theorem Sample.high_bound (s : Sample p) (hp : Best p) (M : ℝ)
    (he : 0 < ε) (he' : ε ≤ 1) (ht : 1 < t) :
    -majorant p M ε t ≤ s.corrected ε t := by
  have hL := s.pos
  have hh := rebate_young s.varies hp.1 ht
    (by positivity : 0 ≤ 1/(ε*s.L))
  have hd := mul_le_of_le_one_left
    (mul_nonneg (sq_nonneg s.L) (defect_nonneg p s.ν (zero_lt_one.trans ht))) he'
  rw [majorant,ite_eq_right ht.not_ge,corrected,bend,s.transform,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hL]
  field_simp at hh ⊢
  linarith only [hh,mul_le_mul_of_nonneg_left hd he.le]

theorem Sample.lower (s : Sample p) (hp : Best p) (hM : s.L^2*s.delta ≤ M)
    (he : 0 < ε) (he' : ε ≤ 1) (ht : 0 < t) :
    -majorant p M ε t ≤ s.corrected ε t := by
  rcases le_or_gt t 1 with h|h
  · exact s.low_bound hp hM he ⟨ht,h⟩
  · exact s.high_bound hp M he he' h

end Response

end MathPapers.OneSidedSmoothing
