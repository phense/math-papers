module

public import SignedAbelRemainder.ZeroIntegral

/-! # The exact weighted explicit formula on a fixed root -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

open VonKochPrimeError.Single
open Complex (ZetaZeroIdx zetaZeroVal)
open scoped ComplexConjugate

open Chebyshev

def G (s : ℝ) : ℝ := ((∫ t in (0:ℝ)..exp s, psi t) - exp s ^ 2 / 2) / exp s

def Q (s : ℝ) : ℝ := G s + C s

def remainder (j : ℕ) (v : ℝ) : ℝ := Q (speed j*v)

def L : ℝ := log (2*π)

lemma G_cont : Continuous G :=
  ((PaperLib.LSeries.continuous_psi1.comp continuous_exp).sub
    ((continuous_exp.pow 2).div_const 2)).div continuous_exp (fun s ↦ (exp_pos s).ne')

lemma Q_cont (rh : RiemannHypothesis) : Continuous Q := G_cont.add (C_cont rh)

lemma remainder_cont (rh : RiemannHypothesis) (j : ℕ) : Continuous (remainder j) :=
  (Q_cont rh).comp (by fun_prop)

lemma remainder_local (rh : RiemannHypothesis) (j : ℕ) : Local (remainder j) :=
  fun _ _ ↦ (remainder_cont rh j).intervalIntegrable _ _

/-- After division by y, the discarded linear term tends to −log(2π). -/
theorem Q_bound (rh : RiemannHypothesis) {s : ℝ} (hs : b ≤ s) :
    |Q s + L| ≤ (|(logDeriv riemannZeta (-1)).re| + 1) / exp s := by
  have h2 : 2 ≤ exp s := (log_le_iff_le_exp (by norm_num)).mp hs
  have hx := exp_pos s
  have h := PaperLib.LSeries.chebyshev_psi1_explicit_formula (one_lt_two.trans_le h2)
  rw [primitive_wave rh s,Complex.re_ofReal_mul] at h
  have ht := (PaperLib.LSeries.abs_trivialZeroTerm_le h2).trans ((div_le_one hx).mpr h2)
  have he : Q s + L = ((logDeriv riemannZeta (-1)).re -
      (1/2 * log ((exp s+1)/(exp s-1)) + exp s/2 * log (1-(exp s)⁻¹ ^ 2))) / exp s := by
    rw [Q,G,C,response_eq rh,Complex.re_ofReal_mul,h,L]
    unfold wave
    field_simp
    ring
  rw [he,abs_div,abs_of_pos hx]
  exact div_le_div_of_nonneg_right ((abs_sub ..).trans (add_le_add le_rfl ht)) hx.le

lemma G_right (s : ℝ) :
    HasDerivWithinAt G (psi (exp s) - exp s - G s) (Ioi s) s := by
  have hx := exp_pos s
  have he := (hasDerivAt_exp s).hasDerivWithinAt (s := Ioi s)
  have hp := (PaperLib.LSeries.hasDerivWithinAt_psi1_Ioi hx.le).comp s he
    (fun _ h ↦ exp_strictMono h)
  refine ((hp.sub ((he.pow 2).div_const 2)).div he hx.ne').congr_deriv ?_
  simp only [G,Pi.sub_apply,Function.comp_apply,Pi.pow_apply]
  field_simp
  ring

lemma transfer_right (rh : RiemannHypothesis) (s : ℝ) :
    HasDerivWithinAt (fun t ↦ Q t - B 0 t)
      (psi (exp s) - exp s - Q s) (Ioi s) s := by
  have he : (fun t ↦ Q t - B 0 t) = fun t ↦ G t - (B 0 t - C t) := by
    funext t; unfold Q; ring
  rw [he]
  refine ((G_right s).fun_sub (difference_deriv rh s).hasDerivWithinAt).congr_deriv ?_
  unfold Q; ring

lemma root_right (rh : RiemannHypothesis) {j : ℕ} (hj : 0 < j) (v : ℝ) :
    HasDerivWithinAt (fun t ↦ (j:ℝ) * (remainder j t - B 0 (speed j*t)))
      (rootPsi j v - exp (speed j*v) - remainder j v) (Ioi v) v := by
  have hs := speed_pos hj
  have h := (transfer_right rh (speed j*v)).comp v
    ((hasDerivAt_id' v).const_mul (speed j)).hasDerivWithinAt (s := Ioi v)
    (fun t ht ↦ mul_lt_mul_of_pos_left (show v < t from ht) hs)
  refine (h.const_mul (j:ℝ)).congr_deriv ?_
  unfold rootPsi remainder
  have hj' : (j:ℝ) ≠ 0 := by positivity
  generalize Q (speed j*v) = q
  generalize psi (exp (speed j*v)) = p
  generalize exp (speed j*v) = y
  unfold speed
  field_simp

/-- No conditionally convergent series for ψ is integrated. -/
theorem psi_transfer (rh : RiemannHypothesis) (r : ℝ) {j : ℕ} (hj : 0 < j)
    {u : ℝ} (hu : b ≤ u) :
    psiIntegral r j u = I r j u - Z r j u +
      j * action r (remainder j) u + weighted r (remainder j) u := by
  have he : Continuous (fun t ↦ exp (speed j*t)) := by fun_prop
  have hl : Local (fun t ↦ exp (speed j*t)) := fun _ _ ↦ he.intervalIntegrable _ _
  have hb : Continuous (fun t ↦ B 0 (speed j*t)) := (B_cont rh 0).comp (by fun_prop)
  have hbl : Local (fun t ↦ B 0 (speed j*t)) := fun _ _ ↦ hb.intervalIntegrable _ _
  have hd : Local (fun t ↦ rootPsi j t - exp (speed j*t)) :=
    fun t ht ↦ (psiLocal j t ht).sub (hl t ht)
  have hq := remainder_local rh j
  have h := action_deriv (F := fun t ↦ (j:ℝ) * (remainder j t - B 0 (speed j*t)))
    (f := fun t ↦ rootPsi j t - exp (speed j*t) - remainder j t) hu
    (continuous_const.mul ((remainder_cont rh j).sub hb)).continuousOn
    (fun v _ ↦ root_right rh hj v) (fun v hv ↦ (hd v hv).sub (hq v hv)) r
  rw [action_const_mul,action_sub hq hbl _ hu,weighted_sub hd hq _ hu,
    weighted_sub (psiLocal j) hl _ hu] at h
  change (j:ℝ) * (action r (remainder j) u - _) =
    psiIntegral r j u - I r j u - weighted r (remainder j) u at h
  unfold Z
  linarith

end
end MathPapers.SignedAbel
