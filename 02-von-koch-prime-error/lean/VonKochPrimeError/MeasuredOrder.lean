module

public import VonKochPrimeError.SampleSpectrum
import PaperLib.NumberTheory.ZetaZeroCorrelation.ZeroCounting

/-!
# An integer readout at a prescribed frequency

Divide by the response for one zero, take the real part and
round to the nearest natural number. The target is the analytic
order of the Riemann zeta function, including zero at nonzeros.
-/

@[expose] public section
open Real Set Filter RiemannZeta
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

def critical (w : ℝ) : ℂ := 1/2 + w*Complex.I

lemma critical_re (w : ℝ) : (critical w).re = 1/2 := by simp [critical]

lemma critical_im (w : ℝ) : (critical w).im = w := by simp [critical]

lemma unit_response {P : ℝ} (hp : 0 < P) (w : ℝ) :
    singleAtom P (critical w) ≠ 0 := by
  have hn : critical w ≠ 0 := by
    intro h
    have := critical_re w
    rw [h] at this
    norm_num at this
  have hh : critical w + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [critical_re] at this
    norm_num at this
  exact mul_ne_zero (mul_ne_zero (by norm_num)
    (div_ne_zero one_ne_zero (mul_ne_zero hn hh))) (factor_ne hp _)

lemma support_order (ρ : Complex.ZetaZeroSupport) :
    Complex.zetaZeroMult ρ = analyticOrderNatAt riemannZeta (ρ:ℂ) := by
  have ha : AnalyticOnNhd ℂ TauCeti.LFunctions.zetaEntireCompletion Set.univ :=
    fun z _ => TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt z
  have hs := Complex.zetaZeroVal_mem_criticalStrip
    ⟨ρ,⟨0,Complex.zetaZeroMult_pos ρ⟩⟩
  rw [Complex.zetaZeroVal_def] at hs
  rw [Complex.zetaZeroMult_def,MeromorphicOn.divisor_eq_analyticOrderNatAt
    ha.meromorphicOn (ha _ (mem_univ _)) (mem_univ _),Int.toNat_natCast,
    PairCorrelation.analyticOrderNatAt_zetaEntireCompletion_eq_zeroMultiplicity
      hs.1 hs.2.1,PairCorrelation.zeroMultiplicity_def]

theorem atom_order (rh : RiemannHypothesis) {P : ℝ} (hp : 0 < P) (w : ℝ) :
    atom P w = (analyticOrderNatAt riemannZeta (critical w):ℂ) *
      singleAtom P (critical w) := by
  have hs : critical w ≠ 1 := by
    intro h
    have := critical_re w
    rw [h] at this
    norm_num at this
  by_cases hz : riemannZeta (critical w) = 0
  · have hh := (Complex.zetaEntireCompletion_eq_zero_iff_riemannZeta_eq_zero
      (by rw [critical_re]; norm_num : 0 < (critical w).re) hs).mpr hz
    let ρ : Complex.ZetaZeroSupport :=
      ⟨critical w,(Complex.divisor_zetaEntireCompletion_ne_zero_iff _).mpr hh⟩
    have he := atom_mult rh hp.le ρ
    rw [support_order,show (ρ:ℂ).im = w from critical_im w] at he
    exact he
  · have hn := not_ne_iff.mp (mt (atom_iff_zero rh hp w).mp hz)
    have ha := analyticOn_riemannZeta _ hs
    have he : analyticOrderNatAt riemannZeta (critical w) = 0 := by
      rw [analyticOrderNatAt,ha.analyticOrderAt_eq_zero.mpr hz]
      rfl
    rw [hn,he,Nat.cast_zero,zero_mul]

def measuredOrder (q a : ℝ) (U : ℕ → ℝ) (w : ℝ) (n : ℕ) : ℕ :=
  ⌊(measurement q a U w n / singleAtom (log q) (critical w)).re + 1/2⌋₊

lemma recover_integer {z c : ℂ} {m : ℕ} (hc : c ≠ 0)
    (h : ‖z - m*c‖ < ‖c‖/2) : ⌊(z/c).re+1/2⌋₊ = m := by
  have h₁ : ‖z/c - m‖ < 1/2 := by
    rw [show z/c - m = (z - m*c)/c by rw [sub_div,mul_div_cancel_right₀ _ hc],norm_div,div_lt_iff₀ (norm_pos_iff.mpr hc)]
    linarith
  have h₂ := (Complex.abs_re_le_norm _).trans_lt h₁
  rw [Complex.sub_re,Complex.natCast_re,abs_lt] at h₂
  exact (Nat.floor_eq_iff (by linarith [(Nat.cast_nonneg (α := ℝ) m)])).mpr
    ⟨by linarith,by linarith⟩


variable {q a : ℝ} {U : ℕ → ℝ}

/-- The starting point depends only on the dilation and the power.
The success condition displays the dependence on frequency, spacing
and the actual mean error, even if they vary with the block. -/
theorem order_test (rh : RiemannHypothesis) (hq : 1 < q) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ (U : ℕ → ℝ) (w d : ℝ), 0 < d → Separated w d →
      noise q a U n + (roundCost (log q) a + resolution (log q) w d) / n <
        ‖singleAtom (log q) (critical w)‖ / 2 →
      measuredOrder q a U w n = analyticOrderNatAt riemannZeta (critical w) := by
  filter_upwards [measurement_error rh hq ha] with n he U w d hd hs hn
  apply recover_integer (unit_response (log_pos hq) w)
  rw [← atom_order rh (log_pos hq)]
  exact (he U w d hd hs).trans_lt hn

/-- A fixed budget strictly below half a unit response suffices.
The noise can concentrate on a subset of the samples. -/
theorem order_stable (rh : RiemannHypothesis) (hq : 1 < q) (ha : 0 < a)
    {w E : ℝ} (he : E < ‖singleAtom (log q) (critical w)‖ / 2)
    (hu : ∀ᶠ n in atTop, noise q a U n ≤ E) :
    ∀ᶠ n in atTop, measuredOrder q a U w n = analyticOrderNatAt riemannZeta (critical w) := by
  obtain ⟨d,hd,hs⟩ := isolated w
  have ht := (tendsto_const_nhds (x := roundCost (log q) a +
    resolution (log q) w d)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [order_test rh hq ha,hu,ht.eventually_lt_const (sub_pos.mpr he)]
    with n hn hn' hr
  exact hn U w d hd hs (by linarith)

theorem order_eventually (rh : RiemannHypothesis) (hq : 1 < q) (ha : 0 < a)
    (hu : Tendsto (noise q a U) atTop (𝓝 0)) (w : ℝ) :
    ∀ᶠ n in atTop, measuredOrder q a U w n = analyticOrderNatAt riemannZeta (critical w) := by
  have hp := norm_pos_iff.mpr (unit_response (log_pos hq) w)
  exact order_stable rh hq ha (E := ‖singleAtom (log q) (critical w)‖ / 4) (by linarith)
    (hu.eventually_le_const (by positivity))

theorem order_exact (rh : RiemannHypothesis) (hq : 1 < q) (ha : 0 < a) (w : ℝ) :
    ∀ᶠ n in atTop, measuredOrder q a (powerValues q a) w n =
      analyticOrderNatAt riemannZeta (critical w) :=
  order_eventually rh hq ha (by simp [funext (exact_noise q a)]) w

theorem Accurate.order {M : ℝ} (h : Accurate q M U) (rh : RiemannHypothesis)
    (hq : 1 < q) (w : ℝ) :
    ∀ᶠ n in atTop, measuredOrder q 2 U w n = analyticOrderNatAt riemannZeta (critical w) :=
  order_eventually rh hq (by norm_num)
    (noise_limit (by norm_num) (fun _ hc => h.near hc)) w

end
end MathPapers.VonKochPrimeError.Single
