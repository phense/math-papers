module

public import SignedAbelRemainder.LowerLayers

/-! # Exact lower-order contributions versus finite inverse-log substitutions -/

@[expose] public section
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology Interval
namespace MathPapers.SignedAbel
noncomputable section

lemma pole_cut {j : ℕ} (hj : 0 < j) {r : ℝ} (hr : 0 < r)
    (gs : List C(K,ℝ)) :
    ¬ (fun u ↦ I r j u - logPolynomial (speed j) r gs u)
      =O[atTop] scale (speed (j+1)) r := by
  have hn (k : ℕ) : ∃ _ : K, (j:ℝ)^(k+1) ≠ 0 := ⟨1,by positivity⟩
  simpa only [poleLayer,pow_zero,one_mul] using (pole_hierarchy hj).obstruction hn
    (speed_pos (by omega)) (speed_anti hj (Nat.lt_succ_self j)) r hr 0 gs

/-- Either single term or their sum. The two truncation lengths need not agree. -/
theorem square_cut (rh : RiemannHypothesis) {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ}
    (hf : f = I r 2 ∨ f = Z r 1 ∨ f = fun u ↦ I r 2 u + Z r 1 u)
    (gs : List C(K,ℝ)) :
    ¬ (fun u ↦ f u - logPolynomial (speed 2) r gs u) =O[atTop] scale (speed 3) r := by
  have he : zeroLayer r 0 = Z r 1 := by funext u; simp [zeroLayer,Z,speed]
  have hp := speed_pos (show 0 < 3 by decide)
  have hl := speed_anti (show 0 < 2 by decide) (show 2 < 3 by decide)
  rcases hf with rfl | rfl | rfl
  · exact pole_cut (by decide) hr gs
  · rw [← he]
    exact (zero_hierarchy rh).obstruction (higher_nonzero rh) hp hl r hr 0 gs
  · have h := (pole_hierarchy (show 0 < 2 by decide)).add (zero_hierarchy rh)
    have hn (k : ℕ) : ∃ z, ((2:ℕ):ℝ)^(k+1) + higherWave k z ≠ 0 := by
      push_cast
      exact combined_nonzero rh k
    simpa only [poleLayer,pow_zero,one_mul,he] using h.obstruction hn hp hl r hr 0 gs

/-- Replace any nonempty part of I₂ + Z₁ by a finite phase polynomial.
Even an arbitrary correction of cube-root size cannot restore fourth-root accuracy. -/
theorem finite_cut_fails (rh : RiemannHypothesis) {r : ℝ} (hr : 0 < r) (c : ℝ)
    {f : ℝ → ℝ} (hf : f = I r 2 ∨ f = Z r 1 ∨ f = fun u ↦ I r 2 u + Z r 1 u)
    (gs : List C(K,ℝ)) {g : ℝ → ℝ} (hg : g =O[atTop] scale (speed 3) r) :
    ¬ (fun u ↦ D r c u + I r 2 u + Z r 1 u - f u + logPolynomial (speed 2) r gs u + g u)
      =O[atTop] scale (speed 4) r := by
  intro h
  have he := expansion rh hr c (show 2 ≤ 3 by decide)
  have hs := scale_mono (speed_anti (show 0 < 3 by decide) (show 3 < 4 by decide)).le r
  apply square_cut rh hr hf gs
  refine ((((he.sub h).trans hs).add hg).sub (I_bound (show 0 < 3 by decide) r)).congr' ?_ .rfl
  filter_upwards with u
  rw [through_three]
  ring

theorem cube_cut_fails (rh : RiemannHypothesis) {r : ℝ} (hr : 0 < r) (c : ℝ)
    (gs : List C(K,ℝ)) :
    ¬ (fun u ↦ D r c u + I r 2 u + Z r 1 u + logPolynomial (speed 3) r gs u)
      =O[atTop] scale (speed 4) r := by
  intro h
  apply pole_cut (show 0 < 3 by decide) hr gs
  refine ((expansion rh hr c (show 2 ≤ 3 by decide)).sub h).congr' ?_ .rfl
  filter_upwards with u
  rw [through_three]
  ring

end
end MathPapers.SignedAbel
