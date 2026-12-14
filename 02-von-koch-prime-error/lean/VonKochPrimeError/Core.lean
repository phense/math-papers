module

public import VonKochPrimeError.Adaptive

/-!
# Von Koch bounds and their converses

The adaptive estimates imply the original fixed-threshold API. The reverse
implications use the Abel identities and the Mellin converse in SchoenfeldTheta.
-/

public section
open Real Asymptotics Filter
namespace MathPapers.VonKochPrimeError

private lemma exp_400_ge_750000 {x : ℝ} (hx : Real.exp 400 ≤ x) : 750000 ≤ x := by
  have h := log_margin ((exp_le_exp.mpr (by norm_num : (80:ℝ) ≤ 400)).trans hx)
  linarith [h.2.1]

/-- Quantitative Schoenfeld bound for `Chebyshev.psi` with explicit secondary saving
`-(1 / 8) * √x * log x` for all `x ≥ exp 400` under `RiemannHypothesis`. -/
theorem abs_psi_sub_self_lt_schoenfeld_with_saving_of_rh (hRH : RiemannHypothesis) {x : ℝ}
    (hx : Real.exp 400 ≤ x) :
    |Chebyshev.psi x - x| <
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) - (1 / 8 : ℝ) * Real.sqrt x * Real.log x := by
  have h := (common_saving hRH ((exp_le_exp.mpr (by norm_num : (120:ℝ) ≤ 400)).trans hx)
    (by norm_num : |(0:ℝ)| ≤ 2)).1
  convert h using 1
  ring

/-- Quantitative Schoenfeld bound for `Chebyshev.theta` with explicit secondary saving
`-(1 / 8) * √x * log x` for all `x ≥ exp 400` under `RiemannHypothesis`. -/
theorem abs_theta_sub_self_lt_schoenfeld_with_saving_of_rh (hRH : RiemannHypothesis) {x : ℝ}
    (hx : Real.exp 400 ≤ x) :
    |Chebyshev.theta x - x| <
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) - (1 / 8 : ℝ) * Real.sqrt x * Real.log x := by
  have h := (common_saving hRH ((exp_le_exp.mpr (by norm_num : (120:ℝ) ≤ 400)).trans hx)
    (by norm_num : |(0:ℝ)| ≤ 2)).2.1
  convert h using 1
  ring

/-- Schoenfeld bound `|ψ(x) - x| < √x (log x)^2 / (8π)` for `x ≥ exp 400` under
`RiemannHypothesis`. -/
theorem abs_psi_sub_self_lt_sqrt_mul_log_sq_div_eight_pi_of_rh (hRH : RiemannHypothesis) {x : ℝ}
    (hx : Real.exp 400 ≤ x) :
    |Chebyshev.psi x - x| < Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) := by
  have hx_750 := exp_400_ge_750000 hx
  have hsaving := abs_psi_sub_self_lt_schoenfeld_with_saving_of_rh hRH hx
  have hpos : 0 < (1 / 8 : ℝ) * Real.sqrt x * Real.log x := by
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    positivity
  linarith

/-- Schoenfeld bound `|θ(x) - x| < √x (log x)^2 / (8π)` for `x ≥ exp 400` under
`RiemannHypothesis`. -/
theorem abs_theta_sub_self_lt_sqrt_mul_log_sq_div_eight_pi_of_rh (hRH : RiemannHypothesis) {x : ℝ}
    (hx : Real.exp 400 ≤ x) :
    |Chebyshev.theta x - x| < Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) := by
  have hx_750 := exp_400_ge_750000 hx
  have hsaving := abs_theta_sub_self_lt_schoenfeld_with_saving_of_rh hRH hx
  have hpos : 0 < (1 / 8 : ℝ) * Real.sqrt x * Real.log x := by
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
    positivity
  linarith

/-- Prime counts with any offset of modulus at most two. -/
theorem prime_saving (rh : RiemannHypothesis) {x c : ℝ} (hx : exp 120 ≤ x) (hc : |c| ≤ 2) :
    |(⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x - c| <
      √x * (log x / (8 * π) - 1/8) := by
  have hp := (exp_pos _).trans_le hx
  have hl := (le_log_iff_exp_le hp).mpr hx
  rw [← mul_lt_mul_iff_left₀ (show 0 < log x by linarith)]
  exact (common_saving rh hx hc).2.2.trans_eq (by ring)

/-- Schoenfeld bound for `π(⌊x⌋₊) - Li(x)`: under `RiemannHypothesis`, there exists `X₀ > 0`
such that `|π(⌊x⌋₊) - Li(x)| < √x log x / (8π)` for all `x > X₀`. -/
theorem exists_abs_primeCounting_sub_logIntegral_lt_sqrt_mul_log_div_eight_pi_of_rh
    (hRH : RiemannHypothesis) :
    ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ < x →
      |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| <
        Real.sqrt x * Real.log x / (8 * Real.pi) := by
  refine ⟨exp 120, exp_pos _, fun x hx ↦ ?_⟩
  have h := prime_saving hRH hx.le (by norm_num : |(0:ℝ)| ≤ 2)
  rw [sub_zero] at h
  rw [mul_sub, ← mul_div_assoc] at h
  linarith [sqrt_pos.mpr ((exp_pos _).trans hx)]

/-- Schoenfeld bound for `π(⌊x⌋₊) - li(x)`: under `RiemannHypothesis`, there exists `X₀ > 0`
such that `|π(⌊x⌋₊) - li(x)| < √x log x / (8π)` for all `x > X₀`. -/
theorem exists_abs_primeCounting_sub_pvLogIntegral_lt_sqrt_mul_log_div_eight_pi_of_rh
    (hRH : RiemannHypothesis) :
    ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ < x →
      |((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x)| <
        Real.sqrt x * Real.log x / (8 * Real.pi) := by
  refine ⟨exp 120, exp_pos _, fun x hx ↦ ?_⟩
  have h := prime_saving hRH hx.le abs_pv_two
  have hp : 1 < x := (one_lt_exp_iff.mpr (by norm_num : (0:ℝ) < 120)).trans hx
  rw [← pvLogIntegral_sub_logIntegral_eq hp, sub_sub_sub_cancel_right] at h
  rw [mul_sub, ← mul_div_assoc] at h
  linarith [sqrt_pos.mpr ((exp_pos _).trans hx)]

/-- Von Koch's `O(√x (log x)^2)` asymptotic error bound for `Chebyshev.psi` under
`RiemannHypothesis`. -/
theorem isBigO_psi_sub_self_of_rh (hRH : RiemannHypothesis) :
    (fun x : ℝ ↦ Chebyshev.psi x - x) =O[atTop] fun x : ℝ ↦ Real.sqrt x * (Real.log x) ^ 2 :=
  hRH.isBigO_psi_sub_self_sqrt_mul_log_sq

/-- Von Koch's `O(√x (log x)^2)` asymptotic error bound for `Chebyshev.theta` under
`RiemannHypothesis`. -/
theorem isBigO_theta_sub_self_of_rh (hRH : RiemannHypothesis) :
    (fun x : ℝ ↦ Chebyshev.theta x - x) =O[atTop] fun x : ℝ ↦ Real.sqrt x * (Real.log x) ^ 2 :=
  hRH.isBigO_theta_sub_self_sqrt_mul_log_sq

/-- Von Koch's `O(√x log x)` asymptotic error bound for `π(⌊x⌋₊) - Li(x)` under
`RiemannHypothesis`. -/
theorem isBigO_primeCounting_sub_logIntegral_of_rh (hRH : RiemannHypothesis) :
    (fun x : ℝ ↦ (⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x) =O[atTop]
      fun x : ℝ ↦ Real.sqrt x * Real.log x :=
  hRH.isBigO_primeCounting_sub_logIntegral_sqrt_mul_log

/-- Von Koch's `O(√x log x)` asymptotic error bound for `π(⌊x⌋₊) - li(x)` under
`RiemannHypothesis`. -/
theorem isBigO_primeCounting_sub_pvLogIntegral_of_rh (hRH : RiemannHypothesis) :
    (fun x : ℝ ↦ (⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x) =O[atTop]
      fun x : ℝ ↦ Real.sqrt x * Real.log x :=
  hRH.isBigO_primeCounting_sub_pvLogIntegral_sqrt_mul_log

/-! ### 4. Six Equivalent Characterizations of the Riemann Hypothesis -/

private lemma forall_abs_psi_sub_lt_rpow_of_exists_eight_pi
    (h : ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      |Chebyshev.psi x - x| < Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x →
      |Chebyshev.psi x - x| < C * x ^ ((1 / 2 : ℝ) + ε) := by
  obtain ⟨X₀, hX₀, hbd⟩ := h
  intro ε hε
  set X₁ : ℝ := max X₀ 1
  set C : ℝ := max (1 / (2 * Real.pi * ε ^ 2)) (Chebyshev.psi X₁ + X₁ + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun x hx1 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  rcases lt_or_ge X₁ x with hbig | hsmall
  · have hmain := hbd x (le_trans (le_max_left _ _) hbig.le)
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    have hlog_rpow : Real.log x ≤ (2 / ε) * x ^ (ε / 2) := by
      calc Real.log x ≤ x ^ (ε / 2) / (ε / 2) := Real.log_le_rpow_div hx_pos.le (half_pos hε)
        _ = (2 / ε) * x ^ (ε / 2) := by field_simp [hε.ne']
    have hlog_sq : (Real.log x) ^ 2 ≤ (4 / ε ^ 2) * x ^ ε := by
      have hsq : (Real.log x) ^ 2 ≤ ((2 / ε) * x ^ (ε / 2)) ^ 2 :=
        pow_le_pow_left₀ hlog_nn hlog_rpow 2
      have hrp : (x ^ (ε / 2)) ^ 2 = x ^ ε := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; push_cast; ring
      calc (Real.log x) ^ 2 ≤ (2 / ε) ^ 2 * (x ^ (ε / 2)) ^ 2 := by linarith
        _ = (4 / ε ^ 2) * x ^ ε := by rw [hrp]; ring
    have hsqrt_rpow : Real.sqrt x * x ^ ε = x ^ ((1 / 2 : ℝ) + ε) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]
    calc |Chebyshev.psi x - x|
        < Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) := hmain
      _ ≤ Real.sqrt x * ((4 / ε ^ 2) * x ^ ε) / (8 * Real.pi) := by gcongr
      _ = (1 / (2 * Real.pi * ε ^ 2)) * (Real.sqrt x * x ^ ε) := by
          field_simp [Real.pi_pos.ne', hε.ne']; ring
      _ = (1 / (2 * Real.pi * ε ^ 2)) * x ^ ((1 / 2 : ℝ) + ε) := by rw [hsqrt_rpow]
      _ ≤ C * x ^ ((1 / 2 : ℝ) + ε) := by gcongr; exact le_max_left _ _
  · have hpsi_nn : 0 ≤ Chebyshev.psi x := Chebyshev.psi_nonneg x
    have hpsi_le : Chebyshev.psi x ≤ Chebyshev.psi X₁ := Chebyshev.psi_mono hsmall
    have habs_le : |Chebyshev.psi x - x| ≤ Chebyshev.psi X₁ + X₁ :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hrpow_ge1 : 1 ≤ x ^ ((1 / 2 : ℝ) + ε) := Real.one_le_rpow hx1.le (by positivity)
    calc |Chebyshev.psi x - x|
        ≤ Chebyshev.psi X₁ + X₁ := habs_le
      _ < Chebyshev.psi X₁ + X₁ + 1 := by linarith
      _ ≤ C := le_max_right _ _
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * x ^ ((1 / 2 : ℝ) + ε) := mul_le_mul_of_nonneg_left hrpow_ge1 hC_pos.le

/-- Characterization 1: `RiemannHypothesis` holds iff `|ψ(x) - x| < C x^(1/2 + ε)` for every
`ε > 0`. -/
theorem riemannHypothesis_iff_forall_abs_psi_sub_lt_rpow :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 < x →
        |Chebyshev.psi x - x| < C * x ^ ((1 / 2 : ℝ) + ε) :=
  ⟨fun hRH ↦ forall_abs_psi_sub_lt_rpow_of_exists_eight_pi
      ⟨Real.exp 400, Real.exp_pos 400,
        fun _ hx ↦ abs_psi_sub_self_lt_sqrt_mul_log_sq_div_eight_pi_of_rh hRH hx⟩,
    fun hpsi ↦ PaperLib.Chebyshev.riemannHypothesis_iff_forall_abs_theta_sub_lt_rpow.mpr
      (exists_abs_theta_sub_lt_rpow_of_psi hpsi)⟩

/-- Characterization 2: `RiemannHypothesis` holds iff there exists `X₀ > 0` such that
`|ψ(x) - x| < √x (log x)^2 / (8π)` for all `x > X₀`. -/
theorem riemannHypothesis_iff_exists_abs_psi_sub_lt_sqrt_mul_log_sq_div_eight_pi :
    RiemannHypothesis ↔
      ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ < x →
        |Chebyshev.psi x - x| < Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) :=
  ⟨fun hRH ↦ ⟨Real.exp 400, Real.exp_pos 400,
      fun _ hx ↦ abs_psi_sub_self_lt_sqrt_mul_log_sq_div_eight_pi_of_rh hRH hx.le⟩,
    fun ⟨X₀, hX₀, hbd⟩ ↦ riemannHypothesis_iff_forall_abs_psi_sub_lt_rpow.mpr
      (forall_abs_psi_sub_lt_rpow_of_exists_eight_pi
        ⟨X₀ + 1, by linarith, fun x hx ↦ hbd x (by linarith)⟩)⟩

/-- Characterization 3: `RiemannHypothesis` holds iff `|π(⌊x⌋₊) - Li(x)| ≤ C x^(1/2 + ε)` on
`[2, ∞)` for every `ε > 0`. -/
theorem riemannHypothesis_iff_forall_abs_primeCounting_sub_logIntegral_le_rpow :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
        |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| ≤ C * x ^ ((1 / 2 : ℝ) + ε) := by
  constructor
  · intro hRH ε hε
    obtain ⟨C₁, hC₁, hbd⟩ := hRH.exists_abs_primeCounting_sub_logIntegral_le_sqrt_mul_log
    refine ⟨C₁ / ε, by positivity, fun x hx2 ↦ ?_⟩
    have hx_pos : 0 < x := by linarith
    have hlog_le : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx_pos.le hε
    calc |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)|
        ≤ C₁ * Real.sqrt x * Real.log x := hbd x hx2
      _ ≤ C₁ * x ^ (1 / 2 : ℝ) * (x ^ ε / ε) := by
          rw [Real.sqrt_eq_rpow]
          gcongr
      _ = (C₁ / ε) * (x ^ (1 / 2 : ℝ) * x ^ ε) := by ring
      _ = (C₁ / ε) * x ^ ((1 / 2 : ℝ) + ε) := by rw [← Real.rpow_add hx_pos]
  · intro hpi
    exact PaperLib.Chebyshev.riemannHypothesis_iff_forall_abs_theta_sub_lt_rpow.mpr
      (exists_abs_theta_sub_lt_rpow_of_primeCounting_sub_logIntegral hpi)

/-- Characterization 4: `RiemannHypothesis` holds iff there exists `X₀ > 0` such that
`|π(⌊x⌋₊) - Li(x)| < √x log x / (8π)` for all `x > X₀`. -/
theorem riemannHypothesis_iff_exists_abs_primeCounting_sub_logIntegral_lt_sqrt_mul_log_div_eight_pi :
    RiemannHypothesis ↔
      ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ < x →
        |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| <
          Real.sqrt x * Real.log x / (8 * Real.pi) := by
  refine ⟨exists_abs_primeCounting_sub_logIntegral_lt_sqrt_mul_log_div_eight_pi_of_rh, ?_⟩
  intro ⟨X₀, _, hbd⟩
  refine riemannHypothesis_iff_forall_abs_primeCounting_sub_logIntegral_le_rpow.mpr fun ε hε ↦ ?_
  set X₁ : ℝ := max X₀ 2
  set K : ℝ := (⌊X₁⌋₊.primeCounting : ℝ) + TauCeti.Real.logIntegral X₁ + 1
  have hX₁_ge2 : 2 ≤ X₁ := le_max_right _ _
  have hK_pos : 0 < K := by
    have hli_nn := TauCeti.Real.logIntegral_nonneg hX₁_ge2
    positivity
  set C : ℝ := max (1 / (8 * Real.pi * ε)) K
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun x hx2 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  rcases lt_or_ge X₁ x with hbig | hsmall
  · have hmain := hbd x (lt_of_le_of_lt (le_max_left _ _) hbig)
    have hlog_le : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx_pos.le hε
    calc |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)|
        ≤ Real.sqrt x * Real.log x / (8 * Real.pi) := hmain.le
      _ ≤ x ^ (1 / 2 : ℝ) * (x ^ ε / ε) / (8 * Real.pi) := by
          rw [Real.sqrt_eq_rpow]
          gcongr
      _ = (1 / (8 * Real.pi * ε)) * (x ^ (1 / 2 : ℝ) * x ^ ε) := by
          field_simp [Real.pi_pos.ne', hε.ne']
      _ = (1 / (8 * Real.pi * ε)) * x ^ ((1 / 2 : ℝ) + ε) := by rw [← Real.rpow_add hx_pos]
      _ ≤ C * x ^ ((1 / 2 : ℝ) + ε) := by gcongr; exact le_max_left _ _
  · have hpi_le : (⌊x⌋₊.primeCounting : ℝ) ≤ (⌊X₁⌋₊.primeCounting : ℝ) :=
      Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono hsmall))
    have hli_le : TauCeti.Real.logIntegral x ≤ TauCeti.Real.logIntegral X₁ :=
      logIntegral_mono hx2 hsmall
    have hli_nn : 0 ≤ TauCeti.Real.logIntegral x := TauCeti.Real.logIntegral_nonneg hx2
    have habs : |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| ≤ K := by
      rw [abs_le]
      have hX₁_li_nn : 0 ≤ TauCeti.Real.logIntegral X₁ := TauCeti.Real.logIntegral_nonneg hX₁_ge2
      constructor <;> dsimp only [K] <;> linarith [Nat.cast_nonneg (α := ℝ) ⌊x⌋₊.primeCounting]
    have hrpow_ge1 : 1 ≤ x ^ ((1 / 2 : ℝ) + ε) :=
      Real.one_le_rpow (by linarith) (by positivity)
    calc |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)|
        ≤ K := habs
      _ ≤ C := le_max_right _ _
      _ = C * 1 := (mul_one _).symm
      _ ≤ C * x ^ ((1 / 2 : ℝ) + ε) := mul_le_mul_of_nonneg_left hrpow_ge1 hC_pos.le

/-- Characterization 5: `RiemannHypothesis` holds iff `|π(⌊x⌋₊) - li(x)| ≤ C x^(1/2 + ε)` on
`[2, ∞)` for every `ε > 0`. -/
theorem riemannHypothesis_iff_forall_abs_primeCounting_sub_pvLogIntegral_le_rpow :
    RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
        |((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x)| ≤ C * x ^ ((1 / 2 : ℝ) + ε) := by
  constructor
  · intro hRH ε hε
    obtain ⟨C₁, hC₁, hbd⟩ := hRH.exists_abs_primeCounting_sub_pvLogIntegral_le_sqrt_mul_log
    refine ⟨C₁ / ε, by positivity, fun x hx2 ↦ ?_⟩
    have hx_pos : 0 < x := by linarith
    have hlog_le : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx_pos.le hε
    calc |((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x)|
        ≤ C₁ * Real.sqrt x * Real.log x := hbd x hx2
      _ ≤ C₁ * x ^ (1 / 2 : ℝ) * (x ^ ε / ε) := by
          rw [Real.sqrt_eq_rpow]
          gcongr
      _ = (C₁ / ε) * (x ^ (1 / 2 : ℝ) * x ^ ε) := by ring
      _ = (C₁ / ε) * x ^ ((1 / 2 : ℝ) + ε) := by rw [← Real.rpow_add hx_pos]
  · intro hpv
    refine riemannHypothesis_iff_forall_abs_primeCounting_sub_logIntegral_le_rpow.mpr fun ε hε ↦ ?_
    obtain ⟨C₁, hC₁, hbd⟩ := hpv ε hε
    refine ⟨C₁ + |Real.pvLogIntegral 2|, by positivity, fun x hx2 ↦ ?_⟩
    have hid : (⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x =
        ((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x) + Real.pvLogIntegral 2 := by
      linarith [Real.pvLogIntegral_sub_logIntegral_eq (by linarith : 1 < x)]
    have htri : |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| ≤
        |((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x)| + |Real.pvLogIntegral 2| := by
      rw [hid]
      exact abs_add_le _ _
    have hrpow_ge1 : 1 ≤ x ^ ((1 / 2 : ℝ) + ε) := Real.one_le_rpow (by linarith) (by positivity)
    calc |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)|
        ≤ C₁ * x ^ ((1 / 2 : ℝ) + ε) + |Real.pvLogIntegral 2| * 1 := by
          linarith [hbd x hx2]
      _ ≤ C₁ * x ^ ((1 / 2 : ℝ) + ε) + |Real.pvLogIntegral 2| * x ^ ((1 / 2 : ℝ) + ε) := by
          gcongr
      _ = (C₁ + |Real.pvLogIntegral 2|) * x ^ ((1 / 2 : ℝ) + ε) := by ring

/-- Characterization 6: `RiemannHypothesis` holds iff there exists `X₀ > 0` such that
`|π(⌊x⌋₊) - li(x)| < √x log x / (8π)` for all `x > X₀`. -/
theorem riemannHypothesis_iff_exists_abs_primeCounting_sub_pvLogIntegral_lt_sqrt_mul_log_div_eight_pi :
    RiemannHypothesis ↔
      ∃ X₀ : ℝ, 0 < X₀ ∧ ∀ x : ℝ, X₀ < x →
        |((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x)| <
          Real.sqrt x * Real.log x / (8 * Real.pi) := by
  refine ⟨exists_abs_primeCounting_sub_pvLogIntegral_lt_sqrt_mul_log_div_eight_pi_of_rh, ?_⟩
  intro ⟨X₀, _, hbd⟩
  refine riemannHypothesis_iff_forall_abs_primeCounting_sub_logIntegral_le_rpow.mpr fun ε hε ↦ ?_
  set X₁ : ℝ := max X₀ 2
  set K : ℝ := (⌊X₁⌋₊.primeCounting : ℝ) + TauCeti.Real.logIntegral X₁ + 1
  have hX₁_ge2 : 2 ≤ X₁ := le_max_right _ _
  have hK_pos : 0 < K := by
    have hli_nn := TauCeti.Real.logIntegral_nonneg hX₁_ge2
    positivity
  set C : ℝ := max (1 / (8 * Real.pi * ε) + |Real.pvLogIntegral 2|) K
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun x hx2 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  rcases lt_or_ge X₁ x with hbig | hsmall
  · have hmain := hbd x (lt_of_le_of_lt (le_max_left _ _) hbig)
    have hlog_le : Real.log x ≤ x ^ ε / ε := Real.log_le_rpow_div hx_pos.le hε
    have hrpow_ge1 : 1 ≤ x ^ ((1 / 2 : ℝ) + ε) := Real.one_le_rpow (by linarith) (by positivity)
    have hid : (⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x =
        ((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x) + Real.pvLogIntegral 2 := by
      linarith [Real.pvLogIntegral_sub_logIntegral_eq (by linarith : 1 < x)]
    have htri : |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| ≤
        |((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x)| + |Real.pvLogIntegral 2| := by
      rw [hid]; exact abs_add_le _ _
    have h1 : |((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x)| ≤
        (1 / (8 * Real.pi * ε)) * x ^ ((1 / 2 : ℝ) + ε) := by
      calc |((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x)|
          ≤ Real.sqrt x * Real.log x / (8 * Real.pi) := hmain.le
        _ ≤ x ^ (1 / 2 : ℝ) * (x ^ ε / ε) / (8 * Real.pi) := by
            rw [Real.sqrt_eq_rpow]
            gcongr
        _ = (1 / (8 * Real.pi * ε)) * (x ^ (1 / 2 : ℝ) * x ^ ε) := by
            field_simp [Real.pi_pos.ne', hε.ne']
        _ = (1 / (8 * Real.pi * ε)) * x ^ ((1 / 2 : ℝ) + ε) := by rw [← Real.rpow_add hx_pos]
    calc |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)|
        ≤ (1 / (8 * Real.pi * ε)) * x ^ ((1 / 2 : ℝ) + ε) + |Real.pvLogIntegral 2| * 1 := by
          linarith
      _ ≤ (1 / (8 * Real.pi * ε)) * x ^ ((1 / 2 : ℝ) + ε) +
            |Real.pvLogIntegral 2| * x ^ ((1 / 2 : ℝ) + ε) := by gcongr
      _ = (1 / (8 * Real.pi * ε) + |Real.pvLogIntegral 2|) * x ^ ((1 / 2 : ℝ) + ε) := by ring
      _ ≤ C * x ^ ((1 / 2 : ℝ) + ε) := by gcongr; exact le_max_left _ _
  · have hpi_le : (⌊x⌋₊.primeCounting : ℝ) ≤ (⌊X₁⌋₊.primeCounting : ℝ) :=
      Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono hsmall))
    have hli_le : TauCeti.Real.logIntegral x ≤ TauCeti.Real.logIntegral X₁ :=
      logIntegral_mono hx2 hsmall
    have hli_nn : 0 ≤ TauCeti.Real.logIntegral x := TauCeti.Real.logIntegral_nonneg hx2
    have habs : |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| ≤ K := by
      rw [abs_le]
      have hX₁_li_nn : 0 ≤ TauCeti.Real.logIntegral X₁ := TauCeti.Real.logIntegral_nonneg hX₁_ge2
      constructor <;> dsimp only [K] <;> linarith [Nat.cast_nonneg (α := ℝ) ⌊x⌋₊.primeCounting]
    have hrpow_ge1 : 1 ≤ x ^ ((1 / 2 : ℝ) + ε) := Real.one_le_rpow (by linarith) (by positivity)
    calc |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)|
        ≤ K := habs
      _ ≤ C := le_max_right _ _
      _ = C * 1 := (mul_one _).symm
      _ ≤ C * x ^ ((1 / 2 : ℝ) + ε) := mul_le_mul_of_nonneg_left hrpow_ge1 hC_pos.le

end MathPapers.VonKochPrimeError
