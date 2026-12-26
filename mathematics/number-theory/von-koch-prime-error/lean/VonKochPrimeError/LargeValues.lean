module

public import VonKochPrimeError.LowZeros
public import VonKochPrimeError.ZeroTail
public import VonKochPrimeError.Signed
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Large values of the prime error on a single interval

The observation interval and the level can vary independently. The
exceptional set controls both Chebyshev functions and every logarithmic
integral with a bounded change of normalization. The argument does not
assume linear independence or a pair correlation conjecture.
-/

@[expose] public section
open Real Set Filter Finset MeasureTheory RiemannZeta ExplicitPrimeAbundancy
open scoped Topology Classical

namespace MathPapers.VonKochPrimeError.Spectrum
noncomputable section

/-- The last term covers all changes of normalization |c| ≤ 2 at once. -/
def jointError (x : ℝ) : ℝ :=
  max |Chebyshev.psi x - x| (max |Chebyshev.theta x - x|
    ((|(⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x|+2)*log x)) / √x

theorem component_bounds {x c : ℝ} (hx : 2 ≤ x) (hc : |c| ≤ 2) :
    |Chebyshev.psi x - x| ≤ √x * jointError x ∧
    |Chebyshev.theta x - x| ≤ √x * jointError x ∧
    |(⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x - c| * log x ≤
      √x * jointError x := by
  have hp : 0 < √x := sqrt_pos_of_pos (by linarith)
  rw [jointError,mul_div_cancel₀ _ hp.ne']
  refine ⟨le_max_left ..,(le_max_left ..).trans (le_max_right ..),?_⟩
  refine le_trans ?_ ((le_max_right ..).trans (le_max_right ..))
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add_right hc _))
    (log_nonneg (by linarith))

lemma joint_le (rh : RiemannHypothesis) {x : ℝ} (hx : exp 80 ≤ x) :
    jointError x ≤ |normalized x| + 3 := by
  obtain ⟨hu,ha,_⟩ := log_margin hx
  have ht := psi_sub_theta_le_two_point_two_sqrt (by linarith : 750000 ≤ x)
  have hs : 0 < √x := by positivity
  have hl : 0 < log x := by linarith
  have hw : √x / log x ^ 2 * log x ≤ √x / 10 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left (show 10 * log x ≤ log x ^ 2 by nlinarith) hs.le]
  have hθ := Chebyshev.theta_le_psi x
  have hu' := le_abs_self (Chebyshev.psi x - x)
  have hl' := neg_le_abs (Chebyshev.psi x - x)
  have hcount (c : ℝ) (hc : |c| ≤ 2) :
      |(⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x - c| * log x ≤
        |Chebyshev.psi x - x| + 3*√x := by
    have hd := signed_transfer rh hx hc
    unfold defect at hd
    have h₁ := mul_lt_mul_of_pos_right hd.1 hl
    have h₂ := mul_lt_mul_of_pos_right hd.2 hl
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hl.ne'] at h₁ h₂
    rw [← abs_of_pos hl,← abs_mul,abs_le]
    constructor <;> linarith [show 0 < √x / log x ^ 2 * log x by positivity]
  rw [jointError,normalized,abs_div,abs_of_pos hs,div_le_iff₀ hs,add_mul _ 3,div_mul_cancel₀ _ hs.ne']
  refine max_le (by linarith) (max_le (abs_le.mpr ⟨by linarith,by linarith⟩) ?_)
  let v := (⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x
  change (|v|+2)*log x ≤ _
  rcases le_total 0 v with hv|hv
  · rw [abs_of_nonneg hv,← sub_neg_eq_add,← abs_of_nonneg (show 0 ≤ v - -2 by linarith)]
    exact hcount _ (by norm_num)
  · rw [abs_of_nonpos hv,show -v+2 = |v-2| by rw [abs_of_nonpos (by linarith)]; ring]
    exact hcount _ (by norm_num)

lemma physical_energy (S : Finset ℂ) {X : ℝ} (hx : 0 < X) :
    ∫ x in X..2*X, ‖wave S (log x)‖^2 ≤ 2*X*energy S (log X) := by
  let f (t : ℝ) := ‖wave S t‖^2
  have hc : Continuous f := (wave_continuous S).norm.pow _
  have hx' : X ≤ 2*X := by linarith
  have hn : ∀ x ∈ Set.uIcc X (2*X), x ≠ 0 := by
    rw [uIcc_of_le hx']
    exact fun _ h => (hx.trans_le h.1).ne'
  have hg : ContinuousOn (f ∘ log) (Set.uIcc X (2*X)) :=
    hc.comp_continuousOn (continuousOn_log.mono (fun x h => hn _ h))
  have hi : ContinuousOn (fun x : ℝ => x⁻¹) (Set.uIcc X (2*X)) :=
    continuousOn_id.inv₀ hn
  have he := intervalIntegral.integral_comp_mul_deriv (f := log) (f' := fun x => x⁻¹)
    (fun x h => hasDerivAt_log (hn x h)) hi hc
  change (∫ x in X..2*X, (f ∘ log) x) ≤ _
  calc
    _ ≤ 2*X * ∫ x in X..2*X, (f ∘ log) x * x⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hx' (hg.intervalIntegrable ..)
        ((hg.mul hi).intervalIntegrable .. |>.const_mul _) ?_
      intro x h
      have hp := hx.trans_le h.1
      have hf : 0 ≤ (f ∘ log) x := sq_nonneg _
      rw [← div_eq_mul_inv,← mul_div_assoc,le_div_iff₀ hp]
      exact (mul_le_mul_of_nonneg_left h.2 hf).trans_eq (mul_comm _ _)
    _ ≤ _ := by
      rw [he]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply intervalIntegral.integral_mono_interval le_rfl (log_le_log hx hx') _
        (Eventually.of_forall fun _ => sq_nonneg _) (hc.intervalIntegrable ..)
      rw [log_mul (by norm_num) hx.ne']
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]


private lemma volume_high {X d : ℝ} (hx : 0 < X) (hd : 0 ≤ d) (S : Finset ℂ) :
    d^2 * volume.real {x ∈ Set.Icc X (2*X) | d ≤ ‖wave S (log x)‖} ≤
      2*X*energy S (log X) := by
  let f (x : ℝ) := ‖wave S (log x)‖^2
  have hc : ContinuousOn f (Set.Icc X (2*X)) := by
    have hg := (wave_continuous S).norm.pow 2
    exact hg.comp_continuousOn (continuousOn_log.mono (fun x h => (hx.trans_le h.1).ne'))
  have hi : IntegrableOn f (Set.Icc X (2*X)) volume := hc.integrableOn_Icc
  have he := mul_meas_ge_le_integral_of_nonneg (f := f) (Eventually.of_forall fun _ =>
    sq_nonneg _) hi (d^2)
  rw [measureReal_def,Measure.restrict_apply' measurableSet_Icc,← measureReal_def,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by linarith : X ≤ 2*X)] at he
  refine le_trans ?_ (he.trans (physical_energy S hx))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply measureReal_mono _ (measure_ne_top_of_subset inter_subset_right measure_Icc_lt_top.ne)
  intro x h
  refine ⟨?_,h.1⟩
  change d^2 ≤ ‖wave S (log x)‖ ^ 2
  exact pow_le_pow_left₀ hd h.2 _

/-- All large errors force a large *high*-frequency remainder, even
when T exceeds the common upper cutoff X. -/
theorem high_frequency_witness (rh : RiemannHypothesis) :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ T₀ : ℝ, 2 ≤ X₀ ∧ 32 ≤ T₀ ∧
      ∀ X ≥ X₀, ∀ T ≥ T₀, ∀ x ∈ Set.Icc X (2*X),
      (log T)^2 / (2*π) ≤ jointError x →
        c * log T ≤ ‖wave (shell T X) (log x)‖ := by
  obtain ⟨c,hc,hr⟩ := mass_reserve
  have hc' : 0 < c/2 := by positivity
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop (32:ℝ)).and (hr.and
      ((tendsto_log_atTop.const_mul_atTop hc').eventually (eventually_ge_atTop 3))))
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.1
    ((eventually_ge_atTop (2:ℝ)).and ((eventually_ge_atTop (exp 80)).and
      (tendsto_log_atTop.eventually (local_approximation rh (by norm_num : (0:ℝ) < 1)))))
  refine ⟨c/2,hc',X₀,T₀,(hX₀ X₀ le_rfl).1,(hT₀ T₀ le_rfl).1,?_⟩
  intro X hx T ht x hmem hlarge
  obtain ⟨hx',hx₈₀,happrox⟩ := hX₀ X hx
  obtain ⟨ht',hreserve,hroom⟩ := hT₀ T ht
  have hx₀ : 0 < X := by linarith
  have hp := hx₀.trans_le hmem.1
  have htlog : log x ∈ Set.Icc (log X) (log X + 1) := by
    refine ⟨log_le_log hx₀ hmem.1,(log_le_log hp hmem.2).trans ?_⟩
    rw [log_mul (by norm_num) hx₀.ne']
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he := happrox _ htlog
  rw [exp_log hp,exp_log hx₀] at he
  have hu : |normalized x| ≤ 1 + ‖partialSum X (log x)‖ := by
    have h := norm_sub_le ((normalized x : ℂ) + partialSum X (log x)) (partialSum X (log x))
    rw [add_sub_cancel_right,Complex.norm_real,Real.norm_eq_abs] at h
    linarith
  have hw : ‖partialSum X (log x)‖ ≤ ‖wave (shell T X) (log x)‖ + mass T := by
    rcases le_total T X with hh|hh
    · rw [partialSum_split hh]
      exact (norm_add_le _ _).trans (add_le_add_right (norm_partialSum_le _ _) _)
    · exact (norm_partialSum_le_mass hh _).trans (le_add_of_nonneg_left (norm_nonneg _))
  change 3 ≤ c/2 * log T at hroom
  linarith [joint_le rh (hx₈₀.trans hmem.1)]


private lemma volume_block {X : ℝ} (hx : 0 < X) (p : ℝ → Prop) :
    volume.real {x ∈ Set.Icc X (2*X) | p x} ≤ X := by
  refine (measureReal_mono (show {x ∈ Set.Icc X (2*X) | p x} ⊆ Set.Icc X (2*X)
    from fun _ h => h.1) measure_Icc_lt_top.ne).trans ?_
  rw [volume_real_Icc,max_le_iff]
  constructor <;> linarith

/-- An exceptional set of size O(X/T) at the level (log T)² / (2π).
The same set controls the two Chebyshev functions and every offset. -/
theorem large_values_height (rh : RiemannHypothesis) :
    ∃ C X₀ : ℝ, 0 < C ∧ 2 ≤ X₀ ∧ ∀ X ≥ X₀, ∀ T : ℝ, 1 ≤ T →
      volume.real {x ∈ Set.Icc X (2*X) | log T^2 / (2*π) ≤ jointError x} ≤ C*X/T := by
  obtain ⟨B,hB,henergy⟩ := tail_energy
  obtain ⟨c,hc,X₀,T₀,hX₀,hT₀,hforce⟩ := high_frequency_witness rh
  let C := max T₀ (2*B/c^2)
  have hlo : T₀ ≤ C := le_max_left ..
  have hhi : 2*B/c^2 ≤ C := le_max_right ..
  refine ⟨C,X₀,by linarith,hX₀,fun X hx T ht => ?_⟩
  have hx' : 0 < X := by linarith
  have ht' : 0 < T := by linarith
  rcases le_or_gt T T₀ with h|h
  · refine (volume_block hx' _).trans ((le_div_iff₀ ht').mpr ?_)
    rw [mul_comm X T]
    exact mul_le_mul_of_nonneg_right (h.trans hlo) hx'.le
  have hl : 0 < log T := log_pos (by linarith)
  let U := {x ∈ Set.Icc X (2*X) | c * log T ≤ ‖wave (shell T X) (log x)‖}
  have hsub : {x ∈ Set.Icc X (2*X) | log T^2 / (2*π) ≤ jointError x} ⊆ U :=
    fun x he => ⟨he.1,hforce X hx T h.le x he.1 he.2⟩
  refine (measureReal_mono hsub (measure_ne_top_of_subset
    (show U ⊆ Set.Icc X (2*X) from fun _ he => he.1) measure_Icc_lt_top.ne)).trans ?_
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (mul_pos hc hl))
  calc
    _ ≤ 2*X * energy (shell T X) (log X) := volume_high hx' (mul_pos hc hl).le _
    _ ≤ 2*X * (B * log T^2/T) :=
      mul_le_mul_of_nonneg_left (henergy T (hT₀.trans h.le) X _) (by positivity)
    _ = (c*log T)^2 * ((2*B/c^2)*X/T) := by field_simp
    _ ≤ _ := by gcongr

lemma joint_bounded (rh : RiemannHypothesis) {Y : ℝ} (hy : 2 ≤ Y) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.Icc 2 Y, jointError x ≤ M := by
  obtain ⟨P,hP,hp⟩ := rh.exists_abs_psi_sub_self_le_sqrt_mul_log_sq
  obtain ⟨Q,hQ,hq⟩ := rh.exists_abs_theta_sub_self_le_sqrt_mul_log_sq
  obtain ⟨R,hR,hr⟩ := rh.exists_abs_primeCounting_sub_logIntegral_le_sqrt_mul_log
  have hy' : 0 < Y := by linarith
  have hl : 0 < log Y := log_pos (by linarith)
  let B := max (P*√Y*log Y^2) (max (Q*√Y*log Y^2) ((R*√Y*log Y+2)*log Y))
  have hb : 0 ≤ B := le_max_of_le_left (by positivity)
  refine ⟨B,hb,fun x hx => ?_⟩
  have hx₀ : 0 < x := by linarith [hx.1]
  have hx' : 1 ≤ √x := Real.one_le_sqrt.mpr (by linarith [hx.1])
  have hl' : 0 < log x := log_pos (by linarith [hx.1])
  have hxy := hx.2
  rw [jointError,div_le_iff₀ (sqrt_pos_of_pos hx₀)]
  refine le_trans ?_ (le_mul_of_one_le_right hb hx')
  refine max_le (le_max_of_le_left ((hp x hx.1).trans ?_))
    (le_max_of_le_right (max_le (le_max_of_le_left ((hq x hx.1).trans ?_))
      (le_max_of_le_right ?_)))
  · gcongr
  · gcongr
  · refine (mul_le_mul_of_nonneg_right (add_le_add_left (hr x hx.1) _) hl'.le).trans ?_
    gcongr

/-- The level is arbitrary, including levels depending on X. There is
no loss of a polynomial in V in front of the exponential. -/
theorem large_values (rh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ V : ℝ, 0 ≤ V →
      volume.real {x ∈ Set.Icc X (2*X) | V ≤ jointError x} ≤
        C * X * exp (-√(2*π*V)) := by
  obtain ⟨C,X₀,hC,hX₀,h⟩ := large_values_height rh
  obtain ⟨M,_,hm⟩ := joint_bounded rh (show 2 ≤ 2*X₀ by linarith)
  let D := max C (exp (√(2*π*M)))
  have hd : 0 < D := hC.trans_le (le_max_left ..)
  refine ⟨D,hd,fun X hx V hv => ?_⟩
  have hx' : 0 < X := by linarith
  rw [exp_neg,← div_eq_mul_inv]
  rcases le_or_gt X₀ X with hx₁|hx₁
  · have he := h X hx₁ _ (Real.one_le_exp_iff.mpr (sqrt_nonneg (2*π*V)))
    rw [log_exp,sq_sqrt (by positivity),mul_div_cancel_left₀ _ (by positivity)] at he
    exact he.trans (by gcongr; exact le_max_left ..)
  · rcases le_or_gt V M with hv'|hv'
    · refine (volume_block hx' _).trans ((le_div_iff₀ (exp_pos _)).mpr ?_)
      rw [mul_comm X]
      exact mul_le_mul_of_nonneg_right (le_max_of_le_right (by gcongr)) hx'.le
    · have he : {x ∈ Set.Icc X (2*X) | V ≤ jointError x} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq,Set.notMem_empty,iff_false]
        intro h'
        exact hv'.not_ge (h'.2.trans (hm x ⟨hx.trans h'.1.1,by linarith [h'.1.2]⟩))
      rw [he,measureReal_empty]
      positivity

end
end MathPapers.VonKochPrimeError.Spectrum
