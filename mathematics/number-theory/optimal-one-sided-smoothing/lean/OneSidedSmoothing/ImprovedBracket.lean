module

public import OneSidedSmoothing.Calibration
public import OneSidedSmoothing.Separation
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Calibration and the rational lower estimate
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace LogModulus

variable {p : ℝ → ℝ} {b : ℝ}

theorem comparison_integral (hp : Window p) (hb : 0 < b) :
    IntegrableOn (comparison (law (smooth p)) b) (Ioi 0) ∧
    (∫ t in Ioi 0, comparison (law (smooth p)) b t) =
      J (law (smooth p)) - log b + b*(first (smooth p)*(π/2)) := by
  obtain ⟨hc,he⟩ := charge_integral zero_lt_one hb
  have hf := hp.smooth_window.finite
  have hg := (log_moment_upper hp).1
  have hh : IntegrableOn (fun t ↦ kernel (law (smooth p)) t - charge 1 b t) (Ioi 0) :=
    hf.sub hc
  refine ⟨hh.add (hg.const_mul _),?_⟩
  unfold comparison
  rw [integral_add hh (hg.const_mul _),integral_sub hf hc,he,div_one,integral_const_mul,
    logarithmic_sum_rule hp]
  rfl

theorem calibrated (hp : Window p) (hb : b ∈ Ioc (0:ℝ) 4) :
    2 + b^2 * first (smooth p)^2 / 12 * (1-b^2/480) ≤
      J (law (smooth p)) - log b + b*(first (smooth p)*(π/2)) := by
  obtain ⟨hi,he⟩ := comparison_integral hp hb.1
  obtain ⟨hs,es⟩ := small_integral hb.1 (first (smooth p))
  obtain ⟨hl,el⟩ := large_integral hb.1
  have h₁ := hi.mono_set (show Ioc (0:ℝ) b ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  have h₂ := hi.mono_set (Ioi_subset_Ioi hb.1.le)
  have hc := setIntegral_mono_on hs h₁ measurableSet_Ioc (fun _ ht ↦ lower_small hp hb.2 ht)
  have hd := setIntegral_mono_on hl h₂ measurableSet_Ioi (fun _ ht ↦
    lower_large hb.1 ht (smooth_ne hp (hb.1.trans ht)))
  rw [← Ioc_union_Ioi_eq_Ioi hb.1.le, setIntegral_union
    (show Disjoint (Ioc (0:ℝ) b) (Ioi b) from disjoint_left.mpr fun _ h h' ↦
      (mem_Ioi.mp h').not_ge h.2) measurableSet_Ioi h₁ h₂] at he
  linarith

theorem level_interval (hp : Best p) : 2*level p ∈ Ioc (0:ℝ) (15/4) := by
  have hm := hp.1.smooth_window.first_pos
  have hl := hp.level_identity
  have ha : (level p-1)^2 ≤ 3/4 := by
    apply le_of_mul_le_mul_left _ pi_pos
    linarith only [hp.level_bound,hp.1.coercive,
      mul_le_mul_of_nonneg_left hp.1.square_ge_one pi_pos.le]
  constructor <;> nlinarith

theorem lower_family (hp : Best p) {q : ℝ} (hq : q ∈ Ioc (0:ℝ) (16/15)) :
    2 + log (2/π) + log q - q + (q^2 * 29)/(90*π^2) ≤ seriesValue := by
  let b := 2*level p*q
  let m := first (smooth p)
  have hm : 0 < m := hp.1.smooth_window.first_pos
  have hb : b ∈ Ioc (0:ℝ) 4 := by
    refine ⟨mul_pos (level_interval hp).1 hq.1,?_⟩
    calc
      b ≤ 15/4 * (16/15) := mul_le_mul (level_interval hp).2 hq.2 hq.1.le (by norm_num)
      _ = 4 := by norm_num
  have hd : b * (m * (π/2)) = q := by
    unfold b m
    linarith only [congrArg (fun x ↦ x*q) hp.level_identity]
  have he : b*m = 2/π*q := by
    apply mul_right_cancel₀ pi_pos.ne'
    calc
      b*m*π = 2*q := by linarith
      _ = 2/π*q*π := by field_simp
  have hlog : log b + log m = log (2/π) + log q := by
    rw [← log_mul hb.1.ne' hm.ne',he,log_mul (by positivity) hq.1.ne']
  have hu : b^2*m^2/12*(1-b^2/480) ≥ q^2*29/(90*π^2) := by
    rw [← mul_pow,he]
    calc
      _ = (2/π*q)^2 / 12 * (1 - 4^2/480) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith [hb.1,hb.2]) (by positivity)
  have hh := calibrated hp.1 hb
  rw [hp.series_eq,optimalValue]
  unfold m at *
  linarith only [hh,hu,hlog,hd]

/-- A rational lower bound from q = 16/15. -/
theorem rational_lower : 5834/10000 < seriesValue := by
  obtain ⟨p,hp⟩ := exists_best
  have hh := lower_family hp (q := 16/15) (by constructor <;> norm_num)
  have he : log (2/π) + log (16/15) = -log (15*π/32) := by
    rw [← log_mul (by positivity) (by norm_num),← log_inv]
    congr 1
    field_simp
    norm_num
  have hu : log (15*π/32) < 38706/100000 := by
    rw [log_lt_iff_lt_exp (by positivity)]
    apply lt_of_lt_of_le _ (sum_le_exp_of_nonneg (by norm_num) 7)
    norm_num [Finset.sum_range_succ,Nat.factorial]
    linarith only [pi_lt_d4]
  have hk : 3714/100000 < ((16:ℝ)/15)^2 * 29/(90*π^2) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [pi_lt_d4,pi_pos]
  linarith

end LogModulus

end MathPapers.OneSidedSmoothing
