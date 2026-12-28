-- SPDX-License-Identifier: CC-BY-4.0
module

public import SignedAbelRemainder.Covariance
public import PaperLib.NumberTheory.PrimeCounting.ModifiedMertens.MertensThetaTail

/-! # The signed Abel remainder and the modified Mertens product -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval ComplexConjugate
namespace MathPapers.AbelNicolas
noncomputable section

open SignedAbel
open VonKochPrimeError (defect)
open PaperLib.EulerProduct

/-- The arithmetic functions are used on their common ray starting at log 3. -/
def X (u : ℝ) : ℝ := u^2 / exp (u/2) * defect (exp u) + 2

def Y (u : ℝ) : ℝ := exp (u/2) * u * modifiedMertensRem (exp u) - 2

theorem counting_formula (u : ℝ) :
    X u = u^2 / exp (u/2) * ((⌊exp u⌋₊.primeCounting : ℝ) -
      TauCeti.Real.logIntegral (exp u) - (Chebyshev.theta (exp u) - exp u) / u) + 2 := by
  rw [X,defect,log_exp]

theorem product_formula (u : ℝ) :
    Y u = exp (u/2) * u *
      (log (EulerProduct.mertensGenProd 1 (exp u))⁻¹ - eulerMascheroniConstant -
        log (log (Chebyshev.theta (exp u)))) - 2 := by
  rw [Y,modifiedMertensRem_def,mertensLogSum_eq_neg_log_mertensGenProd_one,log_inv]
  ring

lemma X_eq {u : ℝ} (hu : b ≤ u) : X u = R 2 (2/b) 2 u := by
  have hp := b_pos.trans_le hu
  have h0 : through 2 (2-1) u = 0 := by simp [through]
  rw [R,h0,D_two hu,mob_two,sub_zero,scale,wt,rpow_neg hp.le,rpow_two,X]
  norm_num [speed,show 1 / 2 * u = u/2 by ring]
  field_simp

lemma X_cont (rh : RiemannHypothesis) {u : ℝ} (hu : b ≤ u) :
    ContinuousOn X (Icc b u) :=
  (R_cont rh 2 (2/b) 2 hu).congr fun _ ht ↦ X_eq ht.1

def abel (z : K) : ℝ := -wave 1 z

lemma abel_cont (rh : RiemannHypothesis) : Continuous abel := (wave_cont rh 1).neg

theorem abel_rate (rh : RiemannHypothesis) :
    (fun u ↦ X u - abel (orbit u)) =O[atTop] (fun u : ℝ ↦ u⁻¹) := by
  refine (profile_rate rh (by norm_num : (0:ℝ) < 2) (2/b) (le_refl 2)).congr' ?_ .rfl
  filter_upwards [eventually_ge_atTop b] with u hu
  rw [X_eq hu,← observable_orbit,observable_two,abel]

lemma abel_bound (rh : RiemannHypothesis) (u : ℝ) : |abel (orbit u)| ≤ 1 := by
  rw [abel,abs_neg,wave_orbit]
  exact (A_bound rh 0 _).trans (by linarith [Complex.ramanujanTau_lt])

lemma X_bound (rh : RiemannHypothesis) : ∀ᶠ u in atTop, |X u - 2| ≤ 4 := by
  have ht := (abel_rate rh).trans_tendsto tendsto_inv_atTop_zero
  filter_upwards [Metric.tendsto_nhds.mp ht 1 one_pos] with u hu
  rw [dist_zero_right,Real.norm_eq_abs,abs_lt] at hu
  have ha := abs_le.mp (abel_bound rh u)
  rw [abs_le]
  constructor <;> linarith

lemma measurable_Y : Measurable Y := by
  have hs := mertensLogSum_mono.measurable
  have ht := Chebyshev.theta_mono.measurable
  unfold Y
  simp_rw [modifiedMertensRem_def]
  fun_prop

end
end MathPapers.AbelNicolas
