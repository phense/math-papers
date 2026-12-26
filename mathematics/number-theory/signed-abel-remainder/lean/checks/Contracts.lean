import SignedAbelRemainder.Core

/-!
Test the public mathematics against expanded formulas, independently of pretty printing.
The equalities here also fix the order of the arguments and distinguish natural powers,
real powers and complex powers. No definitions from this test enter the library.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open MathPapers MathPapers.SignedAbel
open VonKochPrimeError (defect)
open Complex (ZetaZeroIdx zetaZeroVal)
open Real Filter MeasureTheory Asymptotics ProbabilityTheory
open scoped Topology

noncomputable section

example (x : ℝ) :
    defect x = (⌊x⌋₊.primeCounting : ℝ) - (∫ t in (2:ℝ)..x, (log t)⁻¹) -
      (Chebyshev.theta x - x) / log x := by
  rw [defect, TauCeti.Real.logIntegral_def]

example {x : ℝ} (hx : 2 ≤ x) :
    defect x = 2 / log 2 + ∫ t in (2:ℝ)..x, (Chebyshev.theta t - t) / (t * log t ^ 2) :=
  VonKochPrimeError.defect_eq hx

example (r c : ℝ) {x : ℝ} (hx : 2 ≤ x) :
    D r c (log x) = c + ∫ t in (2:ℝ)..x, (Chebyshev.theta t - t) / (t * log t ^ r) :=
  (D_integral r c hx).2

example (r : ℝ) (j : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    I r j (log x) = ∫ t in (2:ℝ)..x, t ^ (1 / (j:ℝ) - 1) / log t ^ r :=
  (I_integral r j hx).2

example (rh : RiemannHypothesis) (r : ℝ) {j : ℕ} (hj : 0 < j) {x : ℝ} (hx : 2 ≤ x) :
    let f := fun i : ZetaZeroIdx ↦ 1 / zetaZeroVal i * ∫ t in (2:ℝ)..x,
      (t:ℂ) ^ (zetaZeroVal i / (j:ℂ) - 1) / ((log t ^ r:ℝ):ℂ)
    HasSum f (Z r j (log x):ℂ) ∧ Summable (fun i ↦ ‖f i‖) :=
  Z_integral rh r hj hx

example (u : ℝ) : (A 0 u:ℂ) =
    ∑' i : ZetaZeroIdx, 1 / zetaZeroVal i ^ 2 *
      Complex.exp ((((zetaZeroVal i).im * u:ℝ):ℂ) * Complex.I) :=
  A_series 0 u

example (r u : ℝ) (n : ℕ) :
    T r n u = (ArithmeticFunction.moebius n:ℝ) * I r n u -
      if 2 ∣ n then (ArithmeticFunction.moebius (n/2):ℝ) * Z r (n/2) u else 0 := rfl

example (r c u : ℝ) (n : ℕ) :
    R r c n u = (D r c u - ∑ k ∈ Finset.Icc 2 (n-1), T r k u) /
      (exp ((1/(n:ℝ)) * u) * u^(-r)) - n * (ArithmeticFunction.moebius n:ℝ) := rfl

example {u : ℝ} (hu : log 2 ≤ u) :
    pairPath 2 (2 / log 2) u =
      (u^2 / exp (u/2) * defect (exp u) + 2,
       u^2 / exp (u/4) * (defect (exp u) + I 2 2 u + I 2 3 u + Z 2 1 u)) := by
  have hp := b_pos.trans_le hu
  have he : u ^ (2:ℝ) = u ^ 2 := by norm_num
  have hD := D_two hu
  change D 2 (2 / log 2) u = _ at hD
  rw [pairPath, fourth_residual _ _ hp, hD, he]
  congr 1
  have h0 : through 2 (2-1) u = 0 := by simp [through]
  have hs : speed 2 * u = u/2 := by norm_num [speed]; ring
  rw [R, h0, hD, scale, hs, wt, rpow_neg hp.le, he, mob_two]
  push_cast
  field_simp
  ring

example (rh : RiemannHypothesis) {N : ℕ} (hN : 2 ≤ N) :
    (fun x ↦ defect x - ∑ n ∈ Finset.Icc 2 N, T 2 n (log x))
      =O[atTop] (fun x : ℝ ↦ x ^ (1 / ((N:ℝ) + 1)) / log x ^ 2) :=
  defect_expansion rh hN

example (rh : RiemannHypothesis) {r : ℝ} (hr : 0 < r) (c : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (fun u ↦ R r c n u - (if 2 ∣ n then -((n/2:ℕ):ℝ) * mob (n/2) else 0) *
      A 0 ((1 / ((n/2:ℕ):ℝ)) * u)) =O[atTop] (fun u : ℝ ↦ u⁻¹) :=
  profile_rate rh hr c hn

example (rh : RiemannHypothesis) (ν : Measure (ℝ × ℝ)) :
    (IsProbabilityMeasure ν ∧ ∀ g : BoundedContinuousFunction (ℝ × ℝ) ℝ,
      Tendsto (fun U ↦ (U - log 2)⁻¹ • ∫ u in log 2..U,
        g (R 2 (2/log 2) 2 u, R 2 (2/log 2) 4 u)) atTop (𝓝 (∫ y, g y ∂ν))) ↔
      ν = haarK.map (fun z ↦ (-wave 1 z, 2 * wave 2 z)) := pair_law rh ν

example {ι : Type*} [Fintype ι] (rh : RiemannHypothesis)
    {n : ι → ℕ} (hn : ∀ i, 2 ≤ n i) {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (c : ι → ℝ) (ν : Measure (ι → ℝ)) :
    HasLogLaw (fun u i ↦ R (r i) (c i) (n i) u) ν ↔
      ν = haarK.map (fun z i ↦ coeff (n i) * wave (n i/2) z) :=
  joint_law rh hn hr c ν

example (s : Finset PhaseIndex) (m : PhaseIndex → ℤ) :
    (∫ z, ∏ p ∈ s, coord p z ^ m p ∂haarK) =
      if ∑ p ∈ s, (m p:ℝ) * ((zetaZeroVal p.2).im * (1 / (p.1:ℝ))) = 0 then 1 else 0 :=
  resonance s m

example (rh : RiemannHypothesis) :
    (0 < ∫ x, x.1 * x.2^2 ∂law pair) ∧ ¬ IndepFun Prod.fst Prod.snd (law pair) :=
  ⟨pair_cubic_pos rh, pair_dependent rh⟩

end
