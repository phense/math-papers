module

public import PaperLib.NumberTheory.LFunctions.PsiExplicitFormula
public import PaperLib.NumberTheory.RiemannHypothesis.Quasi
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroMoment

/-!
# A finite trigonometric polynomial for the normalized prime error

Each box contains both signs of the ordinates. Multiplicities are
counted once in the coefficients. Only the passage from the explicit
formula to the trigonometric polynomial requires zero location.
-/

@[expose] public section
open Real Set Filter Finset RiemannZeta
open scoped Topology Classical ComplexConjugate

namespace MathPapers.VonKochPrimeError.Spectrum
noncomputable section

def normalized (x : ℝ) : ℝ := (Chebyshev.psi x - x) / √x

def phase (γ t : ℝ) : ℂ := Complex.exp (Complex.I * γ * t)

def coeff (ρ : ℂ) : ℂ := (zetaZeroOrder ρ : ℂ) / ρ

def wave (S : Finset ℂ) (t : ℝ) : ℂ := ∑ ρ ∈ S, coeff ρ * phase ρ.im t

def partialSum (T : ℝ) := wave (zetaZerosInBox 0 T)

def shell (T U : ℝ) : Finset ℂ := zetaZerosInBox 0 U \ zetaZerosInBox 0 T

lemma mem_shell {T U : ℝ} {ρ : ℂ} :
    ρ ∈ shell T U ↔ ρ ∈ zetaZerosInBox 0 U ∧ T < |ρ.im| := by
  rw [shell,Finset.mem_sdiff]
  refine and_congr_right fun h => ?_
  obtain ⟨hz,hl,hr,_⟩ := mem_zetaZerosInBox.mp h
  simp [hz,hl,hr]

lemma box_mono {T U : ℝ} (h : T ≤ U) : zetaZerosInBox 0 T ⊆ zetaZerosInBox 0 U := by
  intro ρ hρ
  obtain ⟨hz,hl,hr,hi⟩ := mem_zetaZerosInBox.mp hρ
  exact mem_zetaZerosInBox.mpr ⟨hz,hl,hr,hi.trans h⟩

lemma partialSum_split {T U : ℝ} (h : T ≤ U) (t : ℝ) :
    partialSum U t = wave (shell T U) t + partialSum T t := by
  unfold partialSum wave shell
  exact (sum_sdiff (box_mono h)).symm

lemma norm_phase (γ t : ℝ) : ‖phase γ t‖ = 1 := by
  simp [phase,Complex.norm_exp,Complex.mul_re]

lemma norm_coeff (ρ : ℂ) : ‖coeff ρ‖ = (zetaZeroOrder ρ : ℝ) / ‖ρ‖ := by
  simp [coeff]

lemma wave_continuous (S : Finset ℂ) : Continuous (wave S) := by
  unfold wave phase
  fun_prop

lemma norm_wave_le (S : Finset ℂ) (t : ℝ) :
    ‖wave S t‖ ≤ ∑ ρ ∈ S, (zetaZeroOrder ρ : ℝ) / ‖ρ‖ := by
  unfold wave
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp only [norm_mul,norm_phase,mul_one,norm_coeff]

lemma re_eq_half (rh : RiemannHypothesis) {T : ℝ} {ρ : ℂ}
    (hρ : ρ ∈ zetaZerosInBox 0 T) : ρ.re = 1/2 := by
  obtain ⟨hl,hr⟩ := re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
  exact (riemannHypothesis_iff_strip.mp rh) ρ hl hr (mem_zetaZerosInBox.mp hρ).1

lemma phase_cpow (rh : RiemannHypothesis) {x T : ℝ} (hx : 0 < x)
    {ρ : ℂ} (hρ : ρ ∈ zetaZerosInBox 0 T) :
    (x : ℂ) ^ ρ = (√x : ℂ) * phase ρ.im (log x) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_log hx.le,sqrt_eq_rpow,rpow_def_of_pos hx,Complex.ofReal_exp,
    phase,← Complex.exp_add]
  congr 1
  have hz : ρ = (1/2:ℂ) + (ρ.im:ℂ)*Complex.I := by
    nth_rw 1 [← Complex.re_add_im ρ]
    rw [re_eq_half rh hρ]
    push_cast
    rfl
  push_cast
  linear_combination (log x : ℂ) * hz

lemma zero_mode (rh : RiemannHypothesis) {x T : ℝ} (hx : 0 < x)
    {ρ : ℂ} (hρ : ρ ∈ zetaZerosInBox 0 T) :
    (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ =
      (√x : ℂ) * (coeff ρ * phase ρ.im (log x)) := by
  rw [phase_cpow rh hx hρ,coeff]
  ring

/-- All real arguments including jumps, with a freely chosen cutoff. -/
theorem approximation (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x T : ℝ, 2 ≤ x → 2 ≤ T → T ≤ x →
      ‖(normalized x : ℂ) + partialSum T (log x)‖ ≤ C * √x * log x ^ 2 / T := by
  obtain ⟨C,hC,h⟩ := exists_psi_truncated_explicit_formula_real
  refine ⟨C,hC,fun x T hx hT hTx => ?_⟩
  have hx₀ : 0 < x := by linarith
  have hr := sqrt_pos_of_pos hx₀
  have he : (√x:ℂ) * ((normalized x : ℂ) + partialSum T (log x)) =
      (Chebyshev.psi x : ℂ) - (x : ℂ) +
        ∑ ρ ∈ zetaZerosInBox 0 T, (zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ ρ / ρ := by
    rw [mul_add,normalized,Complex.ofReal_div,Complex.ofReal_sub,mul_div_cancel₀ _
      (Complex.ofReal_ne_zero.mpr hr.ne'),partialSum,wave,mul_sum]
    exact congrArg (_ + ·) (sum_congr rfl fun _ hρ => (zero_mode rh hx₀ hρ).symm)
  have he' := h x T hx hT hTx
  rw [← he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr] at he'
  apply le_of_mul_le_mul_left _ hr
  refine he'.trans (le_of_eq ?_)
  calc
    C * (x * log x ^ 2 / T) = C * ((√x)^2 * log x ^ 2 / T) := by rw [sq_sqrt hx₀.le]
    _ = _ := by ring


/-- A single height works over each unit interval in log coordinates,
and the error tends to zero uniformly with the left endpoint. -/
theorem local_approximation (rh : RiemannHypothesis) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop, ∀ t ∈ Set.Icc Y (Y+1),
      ‖(normalized (exp t) : ℂ) + partialSum (exp Y) t‖ ≤ ε := by
  obtain ⟨C,hC,h⟩ := approximation rh
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 1/2))).const_mul (16*C*exp (1/2))
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε),eventually_ge_atTop 1] with Y he hY
  intro t hmem
  have hy : 2 ≤ exp Y := by linarith [Real.add_one_le_exp Y]
  have hxy := exp_le_exp.mpr hmem.1
  have ht' := h _ _ (hy.trans hxy) hy hxy
  rw [log_exp,sqrt_eq_rpow,rpow_def_of_pos (exp_pos _),log_exp] at ht'
  change 16*C*exp (1/2) * ((1/2*Y)^2 * exp (-(1/2*Y))) < ε at he
  refine ht'.trans (le_trans ?_ he.le)
  calc
    _ ≤ C * exp ((Y+1)*(1/2)) * (2*Y)^2 / exp Y := by
      have ht₀ := hmem.1
      have ht₁ := hmem.2
      have ht₂ : 0 ≤ t := by linarith
      gcongr
      linarith
    _ = _ := by
      rw [show (Y+1)*(1/2) = 1/2 + Y + -(1/2*Y) by ring,exp_add,exp_add]
      field_simp
      ring

end
end MathPapers.VonKochPrimeError.Spectrum
