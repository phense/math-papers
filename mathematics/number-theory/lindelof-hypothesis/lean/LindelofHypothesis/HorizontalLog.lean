module

public import LindelofHypothesis.ZetaDisk

/-! # A zero-free strip around a horizontal segment -/

@[expose] public section
open Real Set Filter Metric Finset
open scoped Topology ComplexConjugate
namespace MathPapers.LindelofHypothesis
noncomputable section

section
def zeroWindow (σ H t : ℝ) : Set ℂ :=
  {z | σ < z.re ∧ |z.im-t| ≤ H}

def probeRadius (a σ : ℝ) := 2*(1-exp ((σ-2)/a))

def horizontalProbe (a t : ℝ) (z : ℂ) : ℂ :=
  zeroCenter t + a*Complex.log (1+z/2)

variable {a σ u t : ℝ} {z : ℂ}

theorem probe_radius_lt (a σ : ℝ) : probeRadius a σ < 2 := by
  unfold probeRadius
  linarith [Real.exp_pos ((σ-2)/a)]

theorem probe_radius_one (ha : 0 < a) (ha' : a ≤ 1) (hu : u ≤ 1) :
    1 ≤ probeRadius a u := by
  have he : exp ((u-2)/a) ≤ exp (-1) :=
    Real.exp_le_exp.mpr ((div_le_iff₀ ha).mpr (by linarith))
  rw [Real.exp_neg,inv_eq_one_div] at he
  unfold probeRadius
  have hh : 1/exp 1 ≤ 1/2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp 1])
  linarith

theorem probe_radius_order (ha : 0 < a) (hu : σ < u) : probeRadius a u < probeRadius a σ := by
  unfold probeRadius
  have he := Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (sub_lt_sub_right hu 2) ha)
  linarith

theorem probe_base_bounds (z : ℂ) :
    1-‖z‖/2 ≤ (1+z/2).re ∧ 1-‖z‖/2 ≤ ‖(1:ℂ)+z/2‖ ∧ ‖(1:ℂ)+z/2‖ ≤ 1+‖z‖/2 := by
  have h : ‖z/2‖ = ‖z‖/2 := by rw [norm_div]; norm_num
  have hl : 1-‖z‖/2 ≤ (1+z/2).re := by
    rw [Complex.add_re,Complex.one_re,← h]
    linarith [abs_le.mp (Complex.abs_re_le_norm (z/2))]
  exact ⟨hl,hl.trans (Complex.re_le_norm _),(norm_add_le _ _).trans_eq (by rw [norm_one,h])⟩

theorem probe_diff (a t : ℝ) : DifferentiableOn ℂ (horizontalProbe a t) (ball 0 2) := by
  intro z hz
  have h : 0 < (1+z/2).re := by
    rw [mem_ball_zero_iff] at hz
    linarith [(probe_base_bounds z).1]
  have hl := (Complex.differentiableAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl h))).comp
    z (show DifferentiableAt ℂ (fun w : ℂ => 1+w/2) z by fun_prop)
  exact ((hl.const_mul _).const_add _).differentiableWithinAt

theorem probe_center (a t : ℝ) : horizontalProbe a t 0 = zeroCenter t := by
  simp [horizontalProbe]

theorem probe_inner (ha : 0 < a) (ha' : a*(1+π) ≤ 1/8) (t : ℝ) :
    MapsTo (horizontalProbe a t) (ball 0 (1/2)) (ball (zeroCenter t) (1/2)) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  obtain ⟨_,hl,hu⟩ := probe_base_bounds z
  have hp : 0 < ‖(1:ℂ)+z/2‖ := by linarith
  have hb : |log ‖(1:ℂ)+z/2‖| ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv,inv_eq_one_div] at hh
    have hv : 1/‖(1:ℂ)+z/2‖ ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
    exact abs_le.mpr ⟨by linarith, by linarith [Real.log_le_sub_one_of_pos hp]⟩
  rw [mem_ball,dist_eq_norm,horizontalProbe,add_sub_cancel_left,norm_mul,Complex.norm_of_nonneg ha.le]
  have hn := Complex.norm_le_abs_re_add_abs_im (Complex.log (1+z/2))
  rw [Complex.log_re,Complex.log_im] at hn
  exact (mul_le_mul_of_nonneg_left (hn.trans (add_le_add hb (Complex.abs_arg_le_pi _))) ha.le).trans_lt
    (by linarith)

theorem probe_covers (ha : 0 < a) (t : ℝ) {x : ℝ} (hx : u ≤ x) (hu : x ≤ 2) :
    ∃ z ∈ closedBall (0:ℂ) (probeRadius a u),
      horizontalProbe a t z = (x:ℂ)+t*Complex.I := by
  let y := exp ((x-2)/a)
  have hy : 0 < y := exp_pos _
  have hy' : y ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le)
  refine ⟨((2*(y-1):ℝ):ℂ),?_,?_⟩
  · rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by linarith)]
    have hb : exp ((u-2)/a) ≤ y :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) ha.le)
    unfold probeRadius
    linarith
  · rw [horizontalProbe,show (1:ℂ)+((2*(y-1):ℝ):ℂ)/2 = y by push_cast; ring,
      ← Complex.ofReal_log hy.le,show log y = (x-2)/a from Real.log_exp _,← Complex.ofReal_mul,
      mul_div_cancel₀ _ ha.ne',zeroCenter]
    push_cast
    ring

end

section
variable {σ u a h ε : ℝ}

theorem probe_outer (hσ : 1/2 < σ) (ha : 0 < a) (ha' : a*(1+π) ≤ 1/8)
    (hh : a*π ≤ h) (t : ℝ) :
    MapsTo (horizontalProbe a t) (ball 0 (probeRadius a σ))
      (zeroWindow σ h t ∩ ball (zeroCenter t) (7/4)) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  have hz' := hz.trans (probe_radius_lt _ _)
  obtain ⟨_,hl,hu⟩ := probe_base_bounds z
  have hp : 0 < ‖(1:ℂ)+z/2‖ := by linarith
  have hd : (σ-2)/a < log ‖(1:ℂ)+z/2‖ := by
    rw [← Real.exp_lt_exp,Real.exp_log hp]
    unfold probeRadius at hz
    linarith
  have h₁ := (div_lt_iff₀ ha).mp hd
  have h₂ : log ‖(1:ℂ)+z/2‖ ≤ 1 := by linarith [Real.log_le_sub_one_of_pos hp]
  have h₃ : |a*(1+z/2).arg| ≤ a*π := by
    rw [abs_mul,abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) ha.le
  have hre : (horizontalProbe a t z).re = 2+a*log ‖(1:ℂ)+z/2‖ := by
    simp [horizontalProbe,zeroCenter,Complex.log_re]
  have him : (horizontalProbe a t z).im = t+a*(1+z/2).arg := by
    simp [horizontalProbe,zeroCenter,Complex.log_im]
  refine ⟨⟨by rw [hre]; linarith, by rw [him,add_sub_cancel_left]; exact h₃.trans hh⟩,?_⟩
  rw [mem_ball,dist_eq_norm]
  apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
  rw [Complex.sub_re,Complex.sub_im,hre,him,show (zeroCenter t).re = 2 by simp [zeroCenter],
    show (zeroCenter t).im = t by simp [zeroCenter],add_sub_cancel_left,add_sub_cancel_left]
  have hm : |a*log ‖(1:ℂ)+z/2‖| ≤ 3/2 := by
    rw [abs_le]
    constructor <;> nlinarith [Real.pi_pos]
  nlinarith

theorem probe_scale (hh : 0 < h) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ a*(1+π) ≤ 1/8 ∧ a*π ≤ h := by
  let a := min ((1/8)/(1+π)) (h/π)
  have ha : 0 < a := by unfold a; positivity
  have he : a*(1+π) ≤ 1/8 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  exact ⟨a,ha,by nlinarith [Real.pi_pos],he,(le_div_iff₀ Real.pi_pos).mp (min_le_right _ _)⟩

def horizontalSmall (u ε t : ℝ) : Prop :=
  ∀ x ∈ Set.Icc u 2, ‖riemannZeta ((x:ℂ)+t*Complex.I)‖ ≤ exp (ε*log t)

theorem horizontal_of_zero_free (hσ : 1/2 < σ) (hu : σ < u) (hu' : u ≤ 1)
    (hh : 0 < h) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, (∀ z ∈ zeroWindow σ h t, riemannZeta z ≠ 0) →
      horizontalSmall u ε t := by
  obtain ⟨a,ha,ha₀,ha',hh'⟩ := probe_scale hh
  obtain ⟨B,hB,hb⟩ := zero_disk_growth
  obtain ⟨b,hb₀,hprop⟩ := disk_propagation (probe_radius_one ha ha₀ hu')
    (probe_radius_order ha hu) hB hε
  filter_upwards [eventually_ge_atTop (4:ℝ),hb,zero_height_power hb₀ (by norm_num : (0:ℝ) < 3)]
    with t ht ht' he hn x hx
  obtain ⟨z,hz,hx'⟩ := probe_covers ha t hx.1 hx.2
  rw [← hx']
  have hm := probe_outer hσ ha ha' hh' t
  have hs : MapsTo (horizontalProbe a t) (ball 0 (probeRadius a σ)) (ball (zeroCenter t) 2) :=
    fun w hw => ball_subset_ball (by norm_num : (7/4:ℝ) ≤ 2) (hm hw).2
  refine hprop (f := riemannZeta ∘ horizontalProbe a t) (log_pos (by linarith : 1 < t))
    ((zero_disk_diff ht).comp ((probe_diff a t).mono
      (ball_subset_ball (probe_radius_lt _ _).le)) hs)
    (fun w hw => hn _ (hm hw).1) (fun w hw => ht' _ (ball_subset_closedBall (hs hw)))
    (fun w hw => (zero_disk_inner (probe_inner ha ha' t hw)).trans he) ?_ z hz
  rw [Function.comp_apply,probe_center,Real.exp_neg,inv_eq_one_div]
  exact ((div_le_iff₀ (by positivity)).mpr (by linarith : 1 ≤ 1/2*exp (b*log t))).trans
    (zero_disk_center t)

end

end
end MathPapers.LindelofHypothesis
