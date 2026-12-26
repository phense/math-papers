module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Abel summation with absolutely continuous weights

A Lipschitz window can have corners. The finite sum identity below
uses the fundamental theorem for absolutely continuous functions,
so differentiability at the primes is unnecessary.
-/

@[expose] public section
open Real Set Filter MeasureTheory Chebyshev
open scoped Topology

namespace MathPapers.VonKochPrimeError.Spectrum
noncomputable section

/-- The extension by zero to the left absorbs a prime at the lower
endpoint. The upper endpoint can also be prime. -/
theorem abel_identity {f : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hl : ∀ t, 0 ≤ t → t ≤ a → f t = 0) (hr : f b = 0) :
    (∑ p ∈ ⌊b⌋₊.primesLE, log p * f p) - (∫ t in a..b, f t) =
      -∫ t in a..b, (theta t - t) * deriv f t := by
  let S := ⌊b⌋₊.primesLE
  let g (p : ℕ) (t : ℝ) := log p * (Ici (p:ℝ)).indicator (deriv f) t
  have he (t : ℝ) (ht : t ∈ Icc a b) :
      theta t * deriv f t = ∑ p ∈ S, g p t := by
    have hu : ⌊t⌋₊.primesLE = S.filter (fun p : ℕ => (p:ℝ) ≤ t) := by
      ext p
      rw [Finset.mem_filter,Nat.mem_primesLE,Nat.mem_primesLE,Nat.le_floor_iff (ha.trans ht.1)]
      exact ⟨fun h => ⟨⟨(Nat.le_floor_iff (ha.trans hab)).mpr (h.1.trans ht.2),h.2⟩,h.1⟩,
        fun h => ⟨h.2,h.1.2⟩⟩
    rw [theta_eq_sum_primesLE,hu,Finset.sum_mul,Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [g,Set.indicator_apply,mem_Ici]
    split <;> simp
  have hi (p : ℕ) (_ : p ∈ S) : IntervalIntegrable (g p) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    have hi : IntegrableOn (deriv f) (Icc a b) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf.intervalIntegrable_deriv
    exact (Integrable.indicator hi measurableSet_Ici).const_mul _
  have hev (p : ℕ) (hp : p ∈ S) :
      (∫ t in a..b, g p t) = -(log p * f p) := by
    have hp' : (p:ℝ) ≤ b := (Nat.le_floor_iff (ha.trans hab)).mp (Nat.mem_primesLE.mp hp).1
    have hu : max a (p:ℝ) ≤ b := max_le hab hp'
    have hsub : uIcc (max a (p:ℝ)) b ⊆ uIcc a b := by
      rw [uIcc_of_le hu,uIcc_of_le hab]
      exact Icc_subset_Icc_left (le_max_left ..)
    have hset : Icc a b ∩ Ici (p:ℝ) = Icc (max a (p:ℝ)) b := by
      ext t
      simp only [Set.mem_inter_iff,mem_Icc,mem_Ici,max_le_iff]
      tauto
    have hp'' : f (max a (p:ℝ)) = f p := by
      rcases le_total a (p:ℝ) with h|h
      · rw [max_eq_right h]
      · rw [max_eq_left h,hl a ha le_rfl,hl p (by positivity) h]
    unfold g
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc,setIntegral_indicator measurableSet_Ici,hset,
      integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hu,
      (hf.mono hsub).integral_deriv_eq_sub,hr,hp'']
    ring
  have hs : IntervalIntegrable (fun t => theta t * deriv f t) volume a b := by
    refine (IntervalIntegrable.sum S hi).congr ?_
    rw [uIoc_of_le hab]
    intro t ht
    rw [Finset.sum_apply]
    exact (he t (Ioc_subset_Icc_self ht)).symm
  have hθ : (∫ t in a..b, theta t * deriv f t) = -∑ p ∈ S, log p * f p := by
    rw [intervalIntegral.integral_congr (show EqOn (fun t => theta t * deriv f t)
      (fun t => ∑ p ∈ S, g p t) (uIcc a b) by rw [uIcc_of_le hab]; exact fun t => he t),
      intervalIntegral.integral_finsetSum hi,Finset.sum_congr rfl hev,Finset.sum_neg_distrib]
  have hid : AbsolutelyContinuousOnInterval id a b :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  have hh := hid.integral_mul_deriv_eq_deriv_mul hf
  simp only [id_eq,deriv_id',hr,hl a ha le_rfl,mul_zero,one_mul,sub_zero,zero_sub] at hh
  have ht : IntervalIntegrable (fun t => t * deriv f t) volume a b :=
    hf.intervalIntegrable_deriv.continuousOn_mul continuousOn_id
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub hs ht,hθ,hh]
  unfold S
  ring


/-- The factor 1/t converts logarithmic length to ordinary length. -/
def logWeight (W : ℝ → ℝ) (t : ℝ) : ℝ := W (log t) / t

private lemma weight_change {W : ℝ → ℝ} (hw : ∀ t, |W t| ≤ 1) (hl : LipschitzWith 1 W)
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    |logWeight W x - logWeight W y| ≤ 2*(y-x)/(x*y) := by
  have hy := hx.trans_le hxy
  have he : |W (log x) - W (log y)| ≤ (y-x)/x := by
    have h := hl.dist_le_mul (log x) (log y)
    rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul,
      abs_of_nonpos (sub_nonpos.mpr (log_le_log hx hxy))] at h
    have hh := log_le_sub_one_of_pos (div_pos hy hx)
    rw [log_div hy.ne' hx.ne'] at hh
    rw [sub_div,div_self hx.ne']
    linarith
  have h₁ : logWeight W x - logWeight W y =
      W (log x) * ((y-x)/(x*y)) + (W (log x)-W (log y))/y := by
    unfold logWeight
    field_simp
    ring
  have h₂ : 0 ≤ (y-x)/(x*y) := div_nonneg (sub_nonneg.mpr hxy) (by positivity)
  rw [h₁]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg h₂,abs_div,abs_of_pos hy]
  refine (add_le_add (mul_le_mul_of_nonneg_right (hw _) h₂)
    (div_le_div_of_nonneg_right he hy.le)).trans_eq ?_
  ring

private lemma weight_lipschitz {W : ℝ → ℝ} (hw : ∀ t, |W t| ≤ 1) (hl : LipschitzWith 1 W)
    {a : ℝ} (ha : 0 < a) :
    LipschitzOnWith ⟨2/a^2,by positivity⟩ (logWeight W) (Ici a) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq,Real.dist_eq]
  have h {u v : ℝ} (hu : a ≤ u) (hv : a ≤ v) (huv : u ≤ v) :
      |logWeight W u - logWeight W v| ≤ (2/a^2)*|u-v| := by
    rw [abs_of_nonpos (sub_nonpos.mpr huv),neg_sub,div_mul_eq_mul_div]
    refine (weight_change hw hl (ha.trans_le hu) huv).trans ?_
    exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (sub_nonneg.mpr huv))
      (by positivity) (by rw [sq]; gcongr; linarith)
  rcases le_total x y with hxy|hyx
  · exact h hx hy hxy
  · rw [abs_sub_comm,abs_sub_comm x y]
    exact h hy hx hyx

theorem logWeight_deriv {W : ℝ → ℝ} (hw : ∀ t, |W t| ≤ 1) (hl : LipschitzWith 1 W)
    {x : ℝ} (hx : 0 < x) : |deriv (logWeight W) x| ≤ 8/x^2 := by
  have h := norm_deriv_le_of_lipschitzOn (Ici_mem_nhds (show x/2 < x by linarith))
    (weight_lipschitz hw hl (by positivity))
  rw [Real.norm_eq_abs] at h
  exact h.trans_eq (show 2/(x/2)^2 = 8/x^2 by ring)

theorem logWeight_integral {W : ℝ → ℝ} (hl : LipschitzWith 1 W)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ t in a..b, logWeight W t = ∫ s in log a..log b, W s := by
  have hn : ∀ t ∈ uIcc a b, t ≠ 0 := by
    rw [uIcc_of_le hab]
    exact fun _ ht => (ha.trans_le ht.1).ne'
  simp only [logWeight,div_eq_mul_inv]
  exact intervalIntegral.integral_comp_mul_deriv (f := log) (f' := fun t => t⁻¹)
    (fun t ht => hasDerivAt_log (hn t ht)) (continuousOn_id.inv₀ hn)
    hl.continuous

def primeDensityError (t : ℝ) : ℝ := |theta t - t| / t^2

/-- An absolutely continuous version of prime summation independent
of a zero hypothesis. It holds for signed windows too. -/
theorem window_discrepancy {W : ℝ → ℝ} (hw : ∀ t, |W t| ≤ 1) (hl : LipschitzWith 1 W)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hw₀ : ∀ u ≤ log a, W u = 0) (hw₁ : W (log b) = 0)
    (hi : IntervalIntegrable primeDensityError volume a b) :
    |(∑ p ∈ ⌊b⌋₊.primesLE, log p * (W (log p) / p)) - (∫ s in log a..log b, W s)| ≤
      8 * ∫ t in a..b, primeDensityError t := by
  have hf : AbsolutelyContinuousOnInterval (logWeight W) a b := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval
    exact (weight_lipschitz hw hl ha).mono (by rw [uIcc_of_le hab]; exact Icc_subset_Ici_self)
  have he : ∀ t, 0 ≤ t → t ≤ a → logWeight W t = 0 := by
    intro t ht ht'
    rcases ht.eq_or_lt with rfl|ht
    · simp [logWeight]
    · rw [logWeight,hw₀ _ (log_le_log ht ht'),zero_div]
  have he' : logWeight W b = 0 := by rw [logWeight,hw₁,zero_div]
  change |(∑ p ∈ ⌊b⌋₊.primesLE, log p * logWeight W p) - _| ≤ _
  rw [← logWeight_integral hl ha hab,abel_identity ha.le hab hf he he',abs_neg,
    ← Real.norm_eq_abs,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le hab _ (hi.const_mul 8)
  refine Eventually.of_forall fun t ht => ?_
  rw [Real.norm_eq_abs,abs_mul,primeDensityError]
  exact (mul_le_mul_of_nonneg_left (logWeight_deriv hw hl (ha.trans ht.1)) (abs_nonneg _)).trans_eq
    (by ring)

end
end MathPapers.VonKochPrimeError.Spectrum
