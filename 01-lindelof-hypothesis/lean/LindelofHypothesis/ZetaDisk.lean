module

public import LindelofHypothesis.DiskLog
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.RiemannHypothesis.Littlewood
import Mathlib.Analysis.Complex.Hadamard

/-! # Bounds near 2 + it and interpolation to the critical line -/

@[expose] public section
open Real Set Filter Metric Finset
open scoped Topology ComplexConjugate
namespace MathPapers.LindelofHypothesis
noncomputable section

section
def zeroCenter (t : ℝ) : ℂ := 2 + t*Complex.I

variable {t u r : ℝ} {z : ℂ}

theorem zero_center_coords (hz : z ∈ closedBall (zeroCenter t) r) :
    |z.re - 2| ≤ r ∧ |z.im - t| ≤ r := by
  rw [mem_closedBall,dist_eq_norm] at hz
  exact ⟨by simpa [zeroCenter] using (Complex.abs_re_le_norm _).trans hz,
    by simpa [zeroCenter] using (Complex.abs_im_le_norm _).trans hz⟩

theorem zero_disk_diff (ht : 4 ≤ t) :
    DifferentiableOn ℂ riemannZeta (ball (zeroCenter t) 2) := by
  intro z hz
  have hh := abs_le.mp (zero_center_coords (ball_subset_closedBall hz)).2
  exact (differentiableAt_riemannZeta (by
    intro he; rw [he,Complex.one_im] at hh; linarith)).differentiableWithinAt

theorem zero_disk_inner (hz : z ∈ ball (zeroCenter t) (1/2)) : ‖riemannZeta z‖ ≤ 3 := by
  have h := abs_le.mp (zero_center_coords (ball_subset_closedBall hz)).1
  apply (RiemannZeta.norm_riemannZeta_le_one_add_inv (by linarith : 1 < z.re)).trans
  have hh : 1/(z.re-1) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith

theorem zero_disk_center (t : ℝ) : 1/2 ≤ ‖riemannZeta (zeroCenter t)‖ := by
  have hr : (zeroCenter t).re = 2 := by simp [zeroCenter]
  have h := RiemannZeta.norm_inv_riemannZeta_le_re_of_one_lt (by linarith : 1 < (zeroCenter t).re)
  have he := (h.trans (Complex.re_le_norm _)).trans
    (RiemannZeta.norm_riemannZeta_le_one_add_inv (by simp [hr]))
  rw [norm_inv,Complex.ofReal_re,hr] at he
  have hp := norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_lt_re (by linarith : 1 < (zeroCenter t).re))
  rw [← one_div,div_le_iff₀ hp] at he
  norm_num at he
  linarith

theorem zero_height_power {δ C : ℝ} (hd : 0 < δ) (hC : 0 < C) :
    ∀ᶠ t : ℝ in atTop, C ≤ exp (δ*log t) := by
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (log C/δ))] with t ht
  rw [← Real.log_le_iff_le_exp hC,mul_comm]
  exact (div_le_iff₀ hd).mp ht

theorem zero_disk_growth :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ t : ℝ in atTop, ∀ z ∈ closedBall (zeroCenter t) 2,
      ‖riemannZeta z‖ ≤ exp (B*log t) := by
  obtain ⟨C,A,hC,hA,h⟩ := RiemannZeta.exists_norm_riemannZeta_le_on_strip 0 4
  refine ⟨1+2*A,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),zero_height_power one_pos hC] with t ht he z hz
  obtain ⟨h₁,h₂⟩ := zero_center_coords hz
  rw [abs_le] at h₁ h₂
  have hi : 1 ≤ |z.im| := (by linarith : 1 ≤ z.im).trans (le_abs_self _)
  have ht' : 0 < t := by linarith
  have hu : 1+|z.im| ≤ t^2 := by rw [abs_of_pos (by linarith : 0 < z.im)]; nlinarith
  refine (h z (by linarith) (by linarith) hi).trans ((mul_le_mul he
    (Real.rpow_le_rpow (by positivity) hu hA) (by positivity) (by positivity)).trans_eq ?_)
  rw [Real.rpow_def_of_pos (by positivity),Real.log_pow,← Real.exp_add]
  push_cast
  ring_nf

end

section
def SmallDisk (v : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop, ∀ z ∈ closedBall (zeroCenter t) v,
    ‖riemannZeta z‖ ≤ exp (ε*log t)

theorem disk_edge_radius (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℝ, 1 < v ∧ v < 3/2 ∧
      (ε/2)*(1 - log ((3/2)/v)/log ((7/4)/v)) + B*(log ((3/2)/v)/log ((7/4)/v)) < ε := by
  let a := fun v : ℝ => log ((3/2)/v)/log ((7/4)/v)
  let F := fun v : ℝ => (ε/2)*(1-a v) + B*(a v)
  have hc : ContinuousAt a (3/2) := by
    have hh : log ((7/4)/(3/2)) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    unfold a
    fun_prop (disch := norm_num)
  have hd : ContinuousAt F (3/2) := by unfold F; fun_prop
  have ha : a (3/2) = 0 := by
    unfold a
    rw [div_self (by norm_num : (3/2:ℝ) ≠ 0),log_one,zero_div]
  have h : F (3/2) < ε := by unfold F; rw [ha]; linarith
  have hh : ∀ᶠ v in 𝓝[<] (3/2:ℝ), 1 < v ∧ v < 3/2 ∧ F v < ε := by
    filter_upwards [eventually_mem_nhdsWithin,
      (eventually_gt_nhds (by norm_num : (1:ℝ) < 3/2)).filter_mono nhdsWithin_le_nhds,
      (hd.eventually (gt_mem_nhds h)).filter_mono nhdsWithin_le_nhds] with v hv hv' he
    exact ⟨hv',hv,he⟩
  exact hh.exists

theorem small_disk_edge (h : ∀ v : ℝ, 1 < v → v < 3/2 → SmallDisk v) :
    SmallDisk (3/2) := by
  intro ε hε
  obtain ⟨B,hB,hb⟩ := zero_disk_growth
  obtain ⟨v,hv,hv',he⟩ := disk_edge_radius B hε
  filter_upwards [eventually_ge_atTop (4:ℝ),hb,h v hv hv' (ε/2) (by positivity)]
    with t ht hu hi
  have hd := zero_disk_diff ht
  have h₁ (z : ℂ) (hz : z ∈ sphere (zeroCenter t) v) := hi z (sphere_subset_closedBall hz)
  have h₂ (z : ℂ) (hz : z ∈ sphere (zeroCenter t) (7/4)) := hu z
    (closedBall_subset_closedBall (by norm_num : (7/4:ℝ) ≤ 2) (sphere_subset_closedBall hz))
  intro z hz
  apply interior_maximum hd (by norm_num) (by norm_num) _ hz
  intro w hw
  refine (Complex.norm_le_interp_of_annulus (by linarith : 0 < v) hv' (by norm_num)
    (hd.mono ?_) (hd.continuousOn.mono ?_) h₁ h₂ hw).trans ?_
  rotate_left 2
  · rw [← Real.exp_mul,← Real.exp_mul,← Real.exp_add,Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_right he.le (Real.log_nonneg (by linarith : 1 ≤ t))]
  · intro u hu
    exact mem_ball.mpr (by rw [dist_eq_norm]; exact hu.2.trans (by norm_num))
  · intro u hu
    exact mem_ball.mpr (by rw [dist_eq_norm]; exact hu.2.trans_lt (by norm_num))

theorem lh_of_small_disk (h : SmallDisk (3/2)) : _root_.LindelofHypothesis := by
  rw [lindelofHypothesis_iff_exists_bound]
  intro ε hε
  obtain ⟨T,hT⟩ := eventually_atTop.1 (h ε hε)
  refine ⟨1,one_pos,max 1 T,le_max_left _ _,?_⟩
  intro t ht
  have hp := (lt_of_lt_of_le one_pos (le_trans (le_max_left _ _) ht))
  have hz : (1/2:ℂ)+t*Complex.I ∈ closedBall (zeroCenter t) (3/2) := by
    rw [mem_closedBall,dist_eq_norm,zeroCenter,add_sub_add_right_eq_sub,
      show (1/2:ℂ)-2 = ((-(3/2):ℝ):ℂ) by push_cast; ring,Complex.norm_real]
    norm_num
  rw [one_mul,Real.rpow_def_of_pos hp,mul_comm (log t)]
  exact hT t (le_trans (le_max_right _ _) ht) _ hz

end

end
end MathPapers.LindelofHypothesis
