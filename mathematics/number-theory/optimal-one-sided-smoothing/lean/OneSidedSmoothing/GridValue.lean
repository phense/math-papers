module

public import OneSidedSmoothing.BinSymbol

/-!
# Exact compact formula for the singular cost on the grid
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


theorem reflection {f : ℝ → ℝ} (hi : IntegrableOn f (Ioc 0 π)) :
    (∫ t in Ioc (-π) π, f |t|) = 2 * ∫ t in Ioc 0 π, f t := by
  let g (t : ℝ) := f |t|
  have hg : IntegrableOn g (Ioc 0 π) :=
    hi.congr_fun (fun t ht ↦ by simp [g,abs_of_pos ht.1]) measurableSet_Ioc
  have hp := (intervalIntegrable_iff_integrableOn_Ioc_of_le pi_pos.le).mpr hg
  have hn : IntervalIntegrable g volume (-π) 0 := by
    have hh : IntegrableOn g (Icc 0 π) := by rwa [integrableOn_Icc_iff_integrableOn_Ioc]
    have hn := hh.comp_neg
    rw [Set.neg_Icc,neg_zero,show (fun x ↦ g (-x)) = g by funext; simp [g]] at hn
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_nonpos.mpr pi_pos.le)).mpr
      (hn.mono_set Ioc_subset_Icc_self)
  have he := intervalIntegral.integral_comp_neg (a := 0) (b := π) g
  rw [neg_zero,show (fun x ↦ g (-x)) = g by funext; simp [g]] at he
  change (∫ t in Ioc (-π) π, g t) = _
  rw [← intervalIntegral.integral_of_le (neg_le_self pi_pos.le),
    ← intervalIntegral.integral_add_adjacent_intervals hn hp,← he,← two_mul,
    intervalIntegral.integral_of_le pi_pos.le]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp [abs_of_pos ht.1]

theorem chord_length {t : ℝ} (ht : t ∈ Ioc (-π) π) (hne : t ≠ 0) :
    ‖1-wave t 1‖ = 2*sin (|t|/2) := by
  have hh : |t| ∈ Ioc 0 π := ⟨abs_pos.mpr hne,abs_le.mpr ⟨ht.1.le,ht.2⟩⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (half_pos hh).le).mp
  rw [norm_sub_rev,Complex.norm_sub_one_sq_eq_of_norm_eq_one (wave_norm _ _),
    wave_cos,one_mul,← cos_abs t]
  have hc := cos_two_mul' (|t|/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hc
  nlinarith [sin_sq_add_cos_sq (|t|/2)]

theorem no_cutoff {t : ℝ} (ht : t ∈ Ioc (-π) π) {k : ℤ} (hk : k ≠ 0) :
    1 < |freq t k| := by
  have hb : (1:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have ha : |t| ≤ π := abs_le.mpr ⟨ht.1.le,ht.2⟩
  have hh := abs_sub_abs_le_abs_sub (2*π*(k:ℝ)) t
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π),abs_sub_comm] at hh
  unfold freq
  nlinarith [pi_gt_three]

variable {N : ℕ} {c : ℕ → ℝ}

theorem Weights.fold_grid (hc : Weights N c) (hd : 0 < mean N c)
    {t : ℝ} (ht : t ∈ Ioc (-π) π) (hne : t ≠ 0) :
    fold (evenKernel (mixUniform (grid N c) (mean N c))) t =
      baseline |t| - reduction N c |t| / mean N c := by
  let d := mean N c
  let b := ‖defect (grid N c) t‖ / (d * denom t)
  let r (k : ℤ) := if k = 0 then (if |t| ≤ 1 then 1 else 0)/|t| else (0:ℝ)
  have hr : HasSum r ((if |t| ≤ 1 then (1:ℝ) else 0)/|t|) := hasSum_ite_eq (0:ℤ) ((if |t| ≤ 1 then (1:ℝ) else 0)/|t|)
  have hx := denom_pos ht hne
  have he (k : ℤ) : evenKernel (mixUniform (grid N c) d) (freq t k) =
      factor (freq t k) * b - r k := by
    have hn := freq_nonzero ht hne k
    rw [mix_formula hc.law hd (integrable_grid _) hn]
    congr 1
    · unfold b d defect
      rw [hc.periodic,factor_freq ht hne]
      field_simp
    · by_cases hk : k = 0
      · simp [r,hk,freq]
      · simp [r,hk,(no_cutoff ht hk).not_ge]
  change fold (evenKernel (mixUniform (grid N c) d)) t = _
  rw [fold]
  simp only [he]
  rw [((factor_summable t).hasSum.mul_right b |>.sub hr).tsum_eq,partition_unity,one_mul]
  have hsym : ‖symbol N c |t|‖ = ‖symbol N c t‖ := by
    rcases hne.lt_or_gt with h|h
    · rw [abs_of_neg h,symbol_conj,Complex.norm_conj]
    · rw [abs_of_pos h]
  unfold baseline reduction b d denom
  rw [hc.symbol_defect,norm_mul,chord_length ht hne,hsym]
  have hh := half_pos (t := |t|) ⟨abs_pos.mpr hne,abs_le.mpr ⟨ht.1.le,ht.2⟩⟩
  have ht' := abs_pos.mpr hne
  field_simp
  ring

/-- Only one period remains. The weight is integrable against the modulus deficit. -/
theorem Weights.grid_value (hc : Weights N c) (hd : 0 < mean N c) (a : ℝ) :
    value N a c = log 4 + log a - (∫ t in Ioc 0 π, reduction N c t) / mean N c := by
  obtain ⟨hi,he⟩ := even_integral (hc.law.mix_finite hd (integrable_grid _))
  have hr := hc.reduction_integrable.div_const (mean N c)
  rw [← fold_integral hi,show
    (∫ t in Ioc (-π) π, fold (evenKernel (mixUniform (grid N c) (mean N c))) t) =
    (∫ t in Ioc (-π) π, (fun t ↦ baseline t - reduction N c t / mean N c) |t|) from
    integral_congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae ae_ne_zero] with t ht ht'
      exact hc.fold_grid hd ht ht'),reflection (baseline_integral.1.sub' hr),
    integral_sub baseline_integral.1 hr,baseline_integral.2,integral_div] at he
  unfold value
  linarith

end Histogram

end MathPapers.OneSidedSmoothing
