module

public import SignedAbelRemainder.Modes
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Exact integral representation with one reciprocal zero outside the integral -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

open VonKochPrimeError.Single
open Complex (ZetaZeroIdx zetaZeroVal)
open scoped ComplexConjugate

/-- A single contribution, with no truncation of the logarithmic endpoint expansion. -/
def zeroTerm (r : ℝ) (j : ℕ) (u : ℝ) (i : ZetaZeroIdx) : ℂ :=
  1 / zetaZeroVal i * ∫ v in b..u, mode i (speed j*v) * (wt r v:ℂ)

/-- Summation by parts form of the zero term, real by conjugation. -/
def Z (r : ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  j * action r (fun v ↦ B 0 (speed j*v)) u

private def atom (j : ℕ) (i : ZetaZeroIdx) (v : ℝ) : ℂ := amp 0 i * mode i (speed j*v)

private lemma atom_sum (rh : RiemannHypothesis) (j : ℕ) (v : ℝ) :
    HasSum (fun i ↦ atom j i v) (B 0 (speed j*v):ℂ) := by
  rw [B_complex rh]
  exact response_sum rh (amp_summable rh 0) _

private lemma atom_deriv {j : ℕ} (hj : 0 < j) (i : ZetaZeroIdx) (v : ℝ) :
    HasDerivAt (fun w ↦ (j:ℂ) * atom j i w)
      (1 / zetaZeroVal i * mode i (speed j*v)) v := by
  have hn := Complex.zetaZeroVal_ne_zero i
  have hd : (j:ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  have hm := (mode_deriv i (speed j*v)).scomp v ((hasDerivAt_id' v).const_mul (speed j))
  refine ((hm.const_mul (amp 0 i)).const_mul (j:ℂ)).congr_deriv ?_
  rw [Complex.real_smul]
  simp only [amp,Nat.zero_add, speed, Complex.ofReal_mul, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_natCast]
  field_simp

private lemma term_parts (r : ℝ) {j : ℕ} (hj : 0 < j) {u : ℝ} (hu : b ≤ u)
    (i : ZetaZeroIdx) :
    zeroTerm r j u i = (j:ℂ) * (atom j i u * wt r u - atom j i b * wt r b +
      (r:ℂ) * ∫ v in b..u, atom j i v * (wt (r+1) v:ℂ)) := by
  have hw : ∀ v ∈ [[b,u]], HasDerivAt (fun t ↦ (wt r t:ℂ))
      ((-r:ℂ) * wt (r+1) v) v := by
    intro v hv
    rw [uIcc_of_le hu] at hv
    simpa only [Complex.ofReal_mul,Complex.ofReal_neg] using
      (wt_deriv r (b_pos.trans_le hv.1)).ofReal_comp
  have hw' : ContinuousOn (fun t ↦ (-r:ℂ) * wt (r+1) t) [[b,u]] :=
    continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (wt_cont _ b_pos hu))
  have hm : Continuous (fun v ↦ 1 / zetaZeroVal i * mode i (speed j*v)) := by
    unfold mode; fun_prop
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t ↦ (wt r t:ℂ)) (v := fun t ↦ (j:ℂ) * atom j i t)
    (u' := fun t ↦ (-r:ℂ) * wt (r+1) t)
    (v' := fun t ↦ 1 / zetaZeroVal i * mode i (speed j*t))
    hw (fun t _ ↦ atom_deriv hj i t) hw'.intervalIntegrable (hm.intervalIntegrable _ _)
  have he1 (v : ℝ) : (wt r v:ℂ) * (1 / zetaZeroVal i * mode i (speed j*v)) =
      1 / zetaZeroVal i * (mode i (speed j*v) * (wt r v:ℂ)) := by ring
  have he2 (v : ℝ) : (-r:ℂ) * wt (r+1) v * ((j:ℂ)*atom j i v) =
      ((-r:ℂ)*j) * (atom j i v * (wt (r+1) v:ℂ)) := by ring
  simp_rw [he1,he2] at he
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at he
  unfold zeroTerm
  rw [he]
  ring

private lemma weighted_atom_sum (rh : RiemannHypothesis) (r : ℝ) (j : ℕ) {u : ℝ}
    (hu : b ≤ u) :
    HasSum (fun i ↦ ∫ v in b..u, atom j i v * (wt r v:ℂ))
      (weighted r (fun v ↦ B 0 (speed j*v)) u:ℂ) := by
  let : Countable ZetaZeroIdx := countable_indices
  let f := fun i v ↦ atom j i v * (wt r v:ℂ)
  have hi (i) : IntegrableOn (f i) (Ioc b u) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp
    have hc : Continuous (atom j i) := by unfold atom mode; fun_prop
    exact (hc.continuousOn.mul
      (Complex.continuous_ofReal.comp_continuousOn (wt_cont _ b_pos hu))).intervalIntegrable
  have hnorm (i v) : ‖f i v‖ = ‖amp 0 i‖ * (exp (speed j*v/2) * ‖wt r v‖) := by
    unfold f
    rw [atom,norm_mul,norm_mul,mode_norm rh,
      Complex.norm_real,mul_assoc]
  have hs : Summable (fun i ↦ ∫ v in Ioc b u, ‖f i v‖) := by
    simp_rw [hnorm,integral_const_mul]
    exact (amp_summable rh 0).mul_right _
  have hh := hasSum_integral_of_summable_integral_norm hi hs
  have hv (v : ℝ) : ∑' i, f i v = ((B 0 (speed j*v) * wt r v:ℝ):ℂ) := by
    rw [Complex.ofReal_mul]
    exact ((atom_sum rh j v).mul_right _).tsum_eq
  simp_rw [hv,← intervalIntegral.integral_of_le hu,intervalIntegral.integral_ofReal] at hh
  exact hh

/-- This identifies Z with the requested complex series, including absolute convergence. -/
theorem Z_series (rh : RiemannHypothesis) (r : ℝ) {j : ℕ} (hj : 0 < j)
    {u : ℝ} (hu : b ≤ u) :
    HasSum (zeroTerm r j u) (Z r j u:ℂ) ∧ Summable (fun i ↦ ‖zeroTerm r j u i‖) := by
  suffices hh : HasSum (zeroTerm r j u) (Z r j u:ℂ) from ⟨hh,hh.summable.norm⟩
  unfold Z action
  push_cast
  exact ((((atom_sum rh j u).mul_right (wt r u:ℂ)).sub
    ((atom_sum rh j b).mul_right (wt r b:ℂ))).add
    ((weighted_atom_sum rh (r+1) j hu).mul_left (r:ℂ)) |>.mul_left (j:ℂ)).congr_fun
      (term_parts r hj hu)

lemma Z_cont (rh : RiemannHypothesis) (r : ℝ) (j : ℕ) {u : ℝ} (hu : b ≤ u) :
    ContinuousOn (Z r j) (Icc b u) := by
  have hc : Continuous (fun v ↦ B 0 (speed j*v)) := (B_cont rh 0).comp (by fun_prop)
  have hloc : Local (fun v ↦ B 0 (speed j*v)) := fun _ _ ↦ hc.intervalIntegrable _ _
  have hw := wt_cont r b_pos hu
  rw [uIcc_of_le hu] at hw
  exact continuousOn_const.mul (((hc.continuousOn.mul hw).sub continuousOn_const).add
    (continuousOn_const.mul (prim_cont (hloc.mul_wt _) hu)))

end
end MathPapers.SignedAbel
