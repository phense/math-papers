module

public import VonKochPrimeError.Spectrum
import PaperLib.NumberTheory.ZetaZeroCorrelation.ZeroCounting
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSums
import all PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroSums
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HannContourShift

/-!
# Low frequencies and the leading constant

Translate the finite box convention of the explicit formula into
PaperLib's one-sided sum for the entire completion. Retaining 2π in
the logarithm leaves a reserve proportional to log T.
-/

@[expose] public section
open Real Set Filter Finset RiemannZeta ExplicitPrimeAbundancy
open scoped Topology Classical ComplexConjugate

namespace MathPapers.VonKochPrimeError.Spectrum
noncomputable section

theorem completion_order {ρ : ℂ} {U : ℝ} (h : ρ ∈ zetaZerosInBox 0 U) :
    analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ = zetaZeroOrder ρ := by
  obtain ⟨hl,hr⟩ := re_mem_Ioo_of_mem_zetaZerosInBox le_rfl h
  have hn : ρ ≠ 1 := fun he => by simp [he] at hr
  have he : riemannZeta₁ =ᶠ[𝓝 ρ] (fun z : ℂ => z-1) * riemannZeta := by
    filter_upwards [eventually_ne_nhds hn] with z hz
    rw [Pi.mul_apply,riemannZeta_eq_inv_sub_mul hz,mul_inv_cancel_left₀ (sub_ne_zero.mpr hz)]
  have ha : AnalyticAt ℂ (fun z : ℂ => z-1) ρ := analyticAt_id.sub analyticAt_const
  have hζ : AnalyticAt ℂ riemannZeta ρ := analyticOn_riemannZeta _ hn
  rw [PairCorrelation.analyticOrderNatAt_zetaEntireCompletion_eq_zeroMultiplicity hl hr,
    PairCorrelation.zeroMultiplicity_def,zetaZeroOrder,analyticOrderNatAt,analyticOrderNatAt,
    analyticOrderAt_congr he,analyticOrderAt_mul ha hζ,
    ha.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hn),zero_add]

private def positiveTerm (T U : ℝ) (ρ : ℂ) : ℝ :=
  if T < ρ.im ∧ ρ.im ≤ U then
    (analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ : ℝ) / ρ.im ^ 1 else 0

private theorem positive_sum {T U : ℝ} (ht : 0 ≤ T) :
    ∑ ρ ∈ shell T U, positiveTerm T U ρ = zetaZeroPowSum 1 T U := by
  symm
  refine finsum_eq_sum_of_support_subset (positiveTerm T U) ?_
  intro ρ hρ
  by_cases h : T < ρ.im ∧ ρ.im ≤ U
  · have hz : TauCeti.LFunctions.zetaEntireCompletion ρ = 0 := by
      by_contra hn
      have ho : analyticOrderNatAt TauCeti.LFunctions.zetaEntireCompletion ρ = 0 := by
        have ha := TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt ρ
        rw [analyticOrderNatAt,ha.analyticOrderAt_eq_zero.mpr hn]
        rfl
      exact hρ (by simp [positiveTerm,h,ho])
    obtain ⟨hl,hr,hz'⟩ := PairCorrelation.zetaEntireCompletion_eq_zero_iff.mp hz
    rw [Finset.mem_coe,mem_shell,mem_zetaZerosInBox,abs_of_pos (ht.trans_lt h.1)]
    exact ⟨⟨hz',hl.le,hr.le,h.2⟩,h.1⟩
  · exact False.elim (hρ (by simp [positiveTerm,h]))

lemma shell_conj {T U : ℝ} {ρ : ℂ} (h : ρ ∈ shell T U) : conj ρ ∈ shell T U := by
  obtain ⟨⟨hz,hl,hr,hu⟩,ht⟩ := (mem_shell.trans (and_congr_left' mem_zetaZerosInBox)).mp h
  rw [mem_shell,mem_zetaZerosInBox,Complex.conj_re,Complex.conj_im,abs_neg,_root_.riemannZeta_conj,
    hz,map_zero]
  exact ⟨⟨rfl,hl,hr,hu⟩,ht⟩

lemma order_reflect {ρ : ℂ} {T U : ℝ} (h : ρ ∈ shell T U) :
    zetaZeroOrder (conj ρ) = zetaZeroOrder ρ := by
  rw [← completion_order (mem_shell.mp (shell_conj h)).1,
    ExplicitPrimeAbundancy.analyticOrderNatAt_zetaEntireCompletion_conj_aux,
    completion_order (mem_shell.mp h).1]

def shellWeight (ρ : ℂ) : ℝ := (zetaZeroOrder ρ : ℝ) / |ρ.im|

/-- Both signs of the ordinates, with all multiplicities. -/
lemma diagonal_eq {T U : ℝ} (ht : 0 ≤ T) :
    ∑ ρ ∈ shell T U, shellWeight ρ = 2 * zetaZeroPowSum 1 T U := by
  have he : ∑ ρ ∈ shell T U, positiveTerm T U (conj ρ) =
      ∑ ρ ∈ shell T U, positiveTerm T U ρ :=
    sum_bij' (fun ρ _ => conj ρ) (fun ρ _ => conj ρ)
      (fun _ h => shell_conj h) (fun _ h => shell_conj h)
      (fun _ _ => starRingEnd_self_apply _) (fun _ _ => starRingEnd_self_apply _)
      (fun _ _ => rfl)
  have hh : 2 * zetaZeroPowSum 1 T U =
      ∑ ρ ∈ shell T U, (positiveTerm T U ρ + positiveTerm T U (conj ρ)) := by
    rw [sum_add_distrib,he,positive_sum ht,two_mul]
  rw [hh]
  refine sum_congr rfl fun ρ hρ => ?_
  obtain ⟨hb,hgt⟩ := mem_shell.mp hρ
  have hu := (mem_zetaZerosInBox.mp hb).2.2.2
  have heq : positiveTerm T U ρ + positiveTerm T U (conj ρ) =
      (zetaZeroOrder ρ : ℝ) / |ρ.im| := by
    unfold positiveTerm
    rw [Complex.conj_im,analyticOrderNatAt_zetaEntireCompletion_conj_aux,completion_order hb]
    rcases le_or_gt 0 ρ.im with h|h
    · rw [abs_of_nonneg h] at hgt hu ⊢
      rw [ite_eq_left ⟨hgt,hu⟩,ite_eq_right (fun he => by linarith [he.1]),pow_one,add_zero]
    · rw [abs_of_neg h] at hgt hu ⊢
      rw [ite_eq_right (fun he => by linarith [he.1]),ite_eq_left ⟨hgt,hu⟩,pow_one,zero_add]
  exact heq.symm

theorem mass_shell_le {T U : ℝ} (ht : 0 ≤ T) :
    ∑ ρ ∈ shell T U, ‖coeff ρ‖ ≤ 2 * zetaZeroPowSum 1 T U := by
  rw [← diagonal_eq ht]
  refine sum_le_sum fun ρ hρ => ?_
  have hgt := (mem_shell.mp hρ).2
  rw [shellWeight,norm_coeff]
  exact div_le_div_of_nonneg_left (by positivity) (ht.trans_lt hgt) (Complex.abs_im_le_norm _)


def allowance (T U : ℝ) : ℝ := (log U^2-log T^2)/(2*π)+32

theorem diagonal_le {T U : ℝ} (ht : 10 ≤ T) (hu : T ≤ U) :
    ∑ ρ ∈ shell T U, shellWeight ρ ≤ allowance T U := by
  have ht₀ : 0 < T := by linarith
  have hu₀ := ht₀.trans_le hu
  rw [diagonal_eq ht₀.le]
  refine (mul_le_mul_of_nonneg_left
    (ExplicitPrimeAbundancy.zetaZeroPowSum_one_le ht hu) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [log_div hu₀.ne' (by positivity),log_div ht₀.ne' (by positivity)]
  have hm : ((log U-log (2*π))^2 - (log T-log (2*π))^2) / (2*π) ≤
      (log U^2 - log T^2) / (2*π) :=
    div_le_div_of_nonneg_right (by
      nlinarith [log_le_log ht₀ hu,log_nonneg (show 1 ≤ 2*π by linarith [Real.pi_gt_three])])
      (by positivity)
  have he : 4*(4*log T + 21)/T ≤ 24 := (div_le_iff₀ ht₀).mpr
    (by linarith [log_le_sub_one_of_pos ht₀])
  have he' : 1/T ≤ 1 := (div_le_iff₀ ht₀).mpr (by linarith)
  unfold allowance
  have hh : 4*(4*log T + 21)/T + 8*(1/T-1/U) ≤ 32 := by linarith [one_div_pos.mpr hu₀]
  exact le_trans (le_of_eq (by ring)) (add_le_add hm hh)

def mass (T : ℝ) : ℝ := ∑ ρ ∈ zetaZerosInBox 0 T, ‖coeff ρ‖

lemma norm_partialSum_le (T t : ℝ) : ‖partialSum T t‖ ≤ mass T := by
  simpa only [mass,norm_coeff,partialSum] using norm_wave_le (zetaZerosInBox 0 T) t

/-- Uniform in the height, including cutoffs through a multiple zero. -/
theorem mass_difference {T U : ℝ} (ht : 10 ≤ T) (hu : T ≤ U) :
    mass U - mass T ≤
      (log (U/(2*π))^2 - log (T/(2*π))^2) / (2*π) +
      4 * (4*log T + 21) / T + 8*(1/T - 1/U) := by
  have hadd : ∑ ρ ∈ shell T U, ‖coeff ρ‖ + mass T = mass U :=
    sum_sdiff (box_mono hu)
  have he := (mass_shell_le (U := U) (by linarith : 0 ≤ T)).trans
    (mul_le_mul_of_nonneg_left (zetaZeroPowSum_one_le ht hu) (by norm_num : (0:ℝ) ≤ 2))
  rw [← hadd,add_sub_cancel_right]
  exact he.trans (le_of_eq (by ring))

/-- A linear saving in the low-frequency mass covers one full
logarithmic factor in the standard deviation of the high frequencies. -/
theorem mass_reserve :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ T : ℝ in atTop,
      mass T + 1 + c * log T ≤ log T ^ 2 / (2*π) := by
  let d := log (2*π)
  have hd : 0 < d := log_pos (by linarith [Real.pi_gt_three])
  let c := d / (2*π)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  let C := mass 10 + 1 + d^2/(2*π) + 4*(4*log 10 + 21)/10 + 8/10
  filter_upwards [eventually_ge_atTop 10,(tendsto_log_atTop.const_mul_atTop hc).eventually
    (eventually_ge_atTop C)] with T ht h
  have hp : 0 < T := by linarith
  have he := mass_difference (by norm_num) ht
  rw [log_div hp.ne' (by positivity)] at he
  change C ≤ c * log T at h
  have hf : (log T - log (2*π))^2 / (2*π) =
      log T^2/(2*π) - 2*c*log T + d^2/(2*π) := by unfold c d; ring
  have hn : 0 ≤ log (10/(2*π))^2 / (2*π) := by positivity
  unfold C at h
  rw [sub_div] at he
  linarith [one_div_pos.mpr hp]

/-- At height T below a given cutoff, all frequencies have the same
uniform majorant, including when the observation interval starts early. -/
theorem norm_partialSum_le_mass {U T : ℝ} (h : U ≤ T) (t : ℝ) :
    ‖partialSum U t‖ ≤ mass T :=
  (norm_partialSum_le U t).trans
    (sum_le_sum_of_subset_of_nonneg (box_mono h) fun _ _ _ => norm_nonneg _)

end
end MathPapers.VonKochPrimeError.Spectrum
