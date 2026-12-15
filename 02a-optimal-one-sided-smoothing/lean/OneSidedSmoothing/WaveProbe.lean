module

public import OneSidedSmoothing.Extremum

/-!
# Probing the contact equation by a real modulated interval
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Regularity

def probe (z : ℂ) (t x : ℝ) := (z * wave t x).re * flat x

variable {z : ℂ} {p : ℝ → ℝ} {t s : ℝ}

theorem flat_bound (t : ℝ) : |t| * ‖hat flat t‖ ≤ 2 := by
  have hd : LawAt (Measure.dirac 1) 1 :=
    ⟨inferInstance, by simp, integrable_dirac (by simp), by simp⟩
  have he : surv (Measure.dirac 1) = flat := by
    funext x
    by_cases h : 0 < x <;> by_cases k : x < 1 <;>
      simp [surv,flat,Set.indicator,h,k,measureReal_def,Measure.dirac_apply' _ measurableSet_Ioi]
  have hi := congrArg norm (hd.char_surv t)
  rw [he,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one] at hi
  rw [hi]
  exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith [norm_charFun_le_one (μ := Measure.dirac (1:ℝ)) t])

theorem probe_bound (hz : ‖z‖ ≤ 1) (t x : ℝ) : |probe z t x| ≤ flat x := by
  have hh : |(z * wave t x).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (by simpa using hz)
  rw [probe,abs_mul,abs_of_nonneg (flat_window.nn _)]
  exact mul_le_of_le_one_left (flat_window.nn _) hh

theorem probe_both (hz : ‖z‖ ≤ 1) (t : ℝ) : Both (probe z t) := by
  have hm : AEStronglyMeasurable (probe z t) volume := by
    have hc : Continuous (fun x ↦ (z * wave t x).re) := by unfold wave; fun_prop
    exact hc.aestronglyMeasurable.mul flat_window.l1.aestronglyMeasurable
  have hh : ∀ᵐ x, ‖probe z t x‖ ≤ ‖flat x‖ := ae_of_all _ fun x ↦ by
    simpa only [Real.norm_eq_abs,abs_of_nonneg (flat_window.nn _)] using probe_bound hz t x
  exact ⟨flat_window.l1.mono hm hh,flat_window.l2.of_le hm hh⟩

theorem probe_second (hz : ‖z‖ ≤ 1) (t : ℝ) :
    (∫ s, ‖hat (probe z t) s‖^2) ≤ 2*π := by
  have hb := probe_both hz t
  rw [hb.plancherel]
  refine mul_le_of_le_one_right (by positivity) ?_
  refine (integral_mono hb.l2.integrable_sq flat_window.l1 fun x ↦ ?_).trans_eq flat_window.mass
  have hh := pow_le_pow_left₀ (abs_nonneg _) (probe_bound hz t x) 2
  rwa [sq_abs,show flat x^2 = flat x by simp [flat,Set.indicator]] at hh

theorem probe_integral (hp : Window p) (z : ℂ) (t : ℝ) :
    (∫ x, p x * probe z t x) = (z * hat p t).re := by
  have hi : Integrable (fun x ↦ z * (wave t x * (p x:ℂ))) :=
    (integrable_wave_mul hp.l1.ofReal t).const_mul z
  rw [hat,← integral_const_mul,show (∫ x, z * (wave t x * (p x:ℂ))).re =
    ∫ x, (z * (wave t x * (p x:ℂ))).re from (integral_re hi).symm]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases h : x ∈ Ioo (0:ℝ) 1
  · dsimp only
    rw [probe,flat,indicator_of_mem h,mul_one,← mul_assoc,Complex.re_mul_ofReal,mul_comm]
  · simp [hp.off x h]

theorem probe_mass (z : ℂ) (t : ℝ) :
    (∫ x, probe z t x) = (z * hat flat t).re := by
  rw [← probe_integral flat_window]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ Ioo (0:ℝ) 1 <;> simp [probe,flat,hx]

theorem wave_freq (s t x : ℝ) : wave (s+t) x = wave s x * wave t x := by
  unfold wave
  rw [← Complex.exp_add]
  push_cast
  ring_nf

theorem probe_hat (z : ℂ) (s t : ℝ) :
    2 * hat (probe z t) s = z * hat flat (s+t) + conj z * hat flat (s-t) := by
  have hi (r : ℝ) : Integrable (fun x ↦ wave r x * (flat x:ℂ)) := integrable_wave_mul flat_window.l1.ofReal r
  rw [hat,hat,hat,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add ((hi (s+t)).const_mul z) ((hi (s-t)).const_mul (conj z))]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [probe]
  rw [Complex.ofReal_mul,sub_eq_add_neg, wave_freq,wave_freq,← wave_conj]
  have he := Complex.add_conj (z * wave t x)
  rw [map_mul,Complex.ofReal_mul,Complex.ofReal_ofNat] at he
  linear_combination -(wave s x * (flat x:ℂ)) * he

theorem probe_far (hz : ‖z‖ ≤ 1) (h : 2*|s| ≤ |t|) :
    |t| * ‖hat (probe z t) s‖ ≤ 4 := by
  have he := congrArg norm (probe_hat z s t)
  rw [norm_mul,Complex.norm_ofNat] at he
  have hh := he.trans_le (norm_add_le _ _)
  rw [norm_mul,norm_mul,Complex.norm_conj] at hh
  have hd (x : ℝ) (hx : |t| ≤ 2*|x|) : |t| * (‖z‖*‖hat flat x‖) ≤ 4 := by
    have hk := mul_le_of_le_one_left (norm_nonneg (hat flat x)) hz
    nlinarith only [flat_bound x,mul_le_mul hx hk
      (by positivity) (by positivity)]
  have hu := abs_sub (s+t) s
  rw [add_sub_cancel_left] at hu
  have hv := abs_sub s (s-t)
  rw [sub_sub_cancel] at hv
  linarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg t),hd (s+t) (by linarith),
    hd (s-t) (by linarith)]

end Regularity

end MathPapers.OneSidedSmoothing
