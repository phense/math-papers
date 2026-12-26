module

public import LindelofHypothesis.HorizontalLog
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ReImTopology
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds

/-! # Gaussian damping between nearby horizontal segments -/

@[expose] public section
open Real Set Filter Metric Finset
open scoped Topology ComplexConjugate
namespace MathPapers.LindelofHypothesis
noncomputable section

section
variable {f : ℂ → ℂ} {u x t a b d h D B T ε : ℝ}

theorem frame_maximum (hu : u ≤ x) (hx : x ≤ 2) (ha : a ≤ t) (hb : t ≤ b)
    (hf : DifferentiableOn ℂ f (Set.Icc u 2 ×ℂ Set.Icc a b))
    {M : ℝ}
    (hh : ∀ z : ℂ, z.re ∈ Set.Icc u 2 → (z.im = a ∨ z.im = b) → ‖f z‖ ≤ M)
    (hv : ∀ z : ℂ, (z.re = u ∨ z.re = 2) → z.im ∈ Set.Icc a b → ‖f z‖ ≤ M) :
    ‖f ((x:ℂ)+t*Complex.I)‖ ≤ M := by
  have hc : IsClosed (Set.Icc u 2 ×ℂ Set.Icc a b) := isClosed_Icc.reProdIm isClosed_Icc
  have hd : DifferentiableOn ℂ f (closure (Set.Icc u 2 ×ℂ Set.Icc a b)) := by rwa [hc.closure_eq]
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (isCompact_Icc.isBounded.reProdIm isCompact_Icc.isBounded) hd.diffContOnCl
  · intro z hz
    rw [Complex.frontier_reProdIm,frontier_Icc (ha.trans hb),frontier_Icc (hu.trans hx),
      isClosed_Icc.closure_eq,isClosed_Icc.closure_eq] at hz
    rcases hz with h|h
    · exact hh z h.1 h.2
    · exact hv z h.1 h.2
  · rw [hc.closure_eq,Complex.mem_reProdIm]
    simpa using And.intro (Set.mem_Icc.mpr ⟨hu,hx⟩) (Set.mem_Icc.mpr ⟨ha,hb⟩)

def dampedFrame (f : ℂ → ℂ) (c : ℂ) (L : ℝ) (z : ℂ) :=
  f z * Complex.exp (-(L:ℂ)*(z-c)^2)

theorem frame_estimate {L M : ℝ} {z : ℂ} (ht : 0 < T) (hz : ‖f z‖ ≤ exp (L*T))
    (h : L + D*((z.im-t)^2-(z.re-x)^2) ≤ M) :
    ‖dampedFrame f ((x:ℂ)+t*Complex.I) (D*T) z‖ ≤ exp (M*T) := by
  rw [dampedFrame,norm_mul,Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  simp [pow_two]
  nlinarith only [mul_le_mul_of_nonneg_right h ht.le]

theorem frame_damping (hd : 0 < d) (hu : u+d ≤ x) (hx : x+d ≤ 2)
    (ha : a ≤ t) (hb : t ≤ b) (ha' : t-h ≤ a) (hb' : b ≤ t+h)
    (hD : 0 < D) (hB : B ≤ D*d^2) (hε : 0 < ε) (hh : D*h^2 ≤ ε/2) (ht : 0 < T)
    (hf : DifferentiableOn ℂ f (Set.Icc u 2 ×ℂ Set.Icc a b))
    (hhoriz : ∀ z : ℂ, z.re ∈ Set.Icc u 2 → (z.im = a ∨ z.im = b) → ‖f z‖ ≤ exp (ε/2*T))
    (hvert : ∀ z : ℂ, (z.re = u ∨ z.re = 2) → z.im ∈ Set.Icc a b → ‖f z‖ ≤ exp (B*T)) :
    ‖f ((x:ℂ)+t*Complex.I)‖ ≤ exp (ε*T) := by
  let c := (x:ℂ)+t*Complex.I
  let g := dampedFrame f c (D*T)
  have he : f c = g c := by simp [g,dampedFrame]
  rw [show (x:ℂ)+t*Complex.I = c from rfl,he]
  have hg : DifferentiableOn ℂ g (Set.Icc u 2 ×ℂ Set.Icc a b) :=
    hf.mul (by fun_prop)
  have hi (y : ℝ) (hy : y ∈ Set.Icc a b) : D*(y-t)^2 ≤ ε/2 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hD.le) hh
    nlinarith [hy.1,hy.2]
  apply frame_maximum (by linarith : u ≤ x) (by linarith) ha hb hg
  · intro z hz hm
    apply frame_estimate ht (hhoriz z hz hm)
    have hv := hi z.im (by rcases hm with he|he <;> rw [he] <;> exact
      (by constructor <;> linarith))
    nlinarith only [hv,mul_nonneg hD.le (sq_nonneg (z.re-x))]
  · intro z hz hm
    apply frame_estimate ht (hvert z hz hm)
    have hv : d^2 ≤ (z.re-x)^2 := by rcases hz with hz|hz <;> nlinarith
    nlinarith only [hi _ hm,mul_le_mul_of_nonneg_left hv hD.le,hB,hε]

theorem frame_parameters (hd : 0 < d) (hB : 0 < B) (hε : 0 < ε) :
    ∃ D h : ℝ, 0 < D ∧ 0 < h ∧ h ≤ 1/4 ∧ B ≤ D*d^2 ∧ D*h^2 ≤ ε/2 := by
  let D := B/d^2
  have hp : 0 < D := by unfold D; positivity
  let h := min (1/4) (√((ε/2)/D))
  have hh : 0 < h := by unfold h; positivity
  refine ⟨D,h,hp,hh,min_le_left _ _,(div_mul_cancel₀ _ (by positivity)).symm.le,?_⟩
  rw [mul_comm,← le_div_iff₀ hp]
  exact (Real.le_sqrt hh.le (by positivity)).mp (min_le_right _ _)

end

section
def NearbySmall (u : ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
    ∃ v : ℝ, |v-t| ≤ a ∧ horizontalSmall u ε v

variable {u t h a b ε : ℝ}

theorem nearby_bracket (hw : NearbySmall u)
    (hh : 0 < h) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∃ a b : ℝ, a ≤ t ∧ t ≤ b ∧ t-h ≤ a ∧ b ≤ t+h ∧
      horizontalSmall u ε a ∧ horizontalSmall u ε b := by
  obtain ⟨T,hT⟩ := eventually_atTop.1
    (hw _ (by positivity : 0 < h/2) _ hε)
  filter_upwards [eventually_ge_atTop (T+h)] with t ht
  obtain ⟨a,ha,ha'⟩ := hT (t-h/2) (by linarith)
  obtain ⟨b,hb,hb'⟩ := hT (t+h/2) (by linarith)
  rw [abs_le] at ha hb
  exact ⟨a,b,by linarith,by linarith,by linarith,by linarith,ha',hb'⟩

theorem nearby_frame_subset (hu : 1/2 < u) (hh : h ≤ 1/4) (ha : t-h ≤ a) (hb : b ≤ t+h) :
    (Set.Icc u 2 ×ℂ Set.Icc a b) ⊆ ball (zeroCenter t) 2 := by
  intro z hz
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := Complex.mem_reProdIm.mp hz
  rw [mem_ball,dist_eq_norm]
  apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
  simp [zeroCenter]
  rw [abs_of_nonpos (by linarith : z.re-2 ≤ 0)]
  have he : |z.im-t| ≤ h := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith

theorem nearby_frame_bound (ht : 4 ≤ t) (hε : 0 < ε) {z : ℂ}
    (hu : z.re ∈ Set.Icc u 2) (hh : horizontalSmall u (ε/4) z.im)
    (hz : z ∈ ball (zeroCenter t) 2) : ‖riemannZeta z‖ ≤ exp (ε/2*log t) := by
  have he := hh z.re hu
  rw [Complex.re_add_im] at he
  have hi := abs_le.mp (zero_center_coords (ball_subset_closedBall hz)).2
  have hlog : log z.im ≤ 2*log t := by
    rw [show (2:ℝ)*log t = log (t^2) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by linarith) (by nlinarith)
  exact he.trans (Real.exp_le_exp.mpr (by nlinarith))

theorem nearby_uniform (hu : 1/2 < u) (hu' : u < 1)
    (hw : ∀ L : ℝ, 1/2 < L → L < 1 → NearbySmall L) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ x ∈ Set.Icc u (3/2),
      ‖riemannZeta ((x:ℂ)+t*Complex.I)‖ ≤ exp (ε*log t) := by
  let L := (1/2+u)/2
  let d := u-L
  have hL : 1/2 < L := by unfold L; linarith
  have hL' : L < u := by unfold L; linarith
  have hd : 0 < d := sub_pos.mpr hL'
  obtain ⟨B,hB,hb⟩ := zero_disk_growth
  obtain ⟨D,h,hD,hh,hh',hB',hε'⟩ := frame_parameters hd hB hε
  filter_upwards [eventually_ge_atTop (4:ℝ),hb,
    nearby_bracket (hw L hL (by linarith)) hh (by positivity : 0 < ε/4)] with t ht ht' hp x hx
  obtain ⟨a,b,ha,hb,ha',hb',ha₁,hb₁⟩ := hp
  have hs := nearby_frame_subset hL hh' ha' hb'
  refine frame_damping hd (by unfold d; linarith [hx.1] : L+d ≤ x)
    (by unfold d; linarith [hx.2]) ha hb ha' hb' hD hB' hε hε'
    (log_pos (by linarith : 1 < t)) ((zero_disk_diff ht).mono hs) ?_ ?_
  · intro z hz he
    have hm : z.im ∈ Set.Icc a b := by rcases he with he|he <;> rw [he] <;> constructor <;> linarith
    apply nearby_frame_bound ht hε hz _ (hs (Complex.mem_reProdIm.mpr ⟨hz,hm⟩))
    rcases he with he|he <;> rwa [he]
  · intro z he hz
    have hm : z.re ∈ Set.Icc L 2 := by rcases he with he|he <;> rw [he] <;> constructor <;> linarith
    exact ht' z (ball_subset_closedBall (hs (Complex.mem_reProdIm.mpr ⟨hm,hz⟩)))

end

section
theorem small_disk_of_nearby
    (hw : ∀ L : ℝ, 1/2 < L → L < 1 → NearbySmall L)
    {v : ℝ} (hv : 1 < v) (hv' : v < 3/2) : SmallDisk v := by
  intro ε hε
  obtain ⟨T,hT⟩ := eventually_atTop.1 (nearby_uniform (by linarith : 1/2 < 2-v)
    (by linarith) hw (by positivity : 0 < ε/2))
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop (T+2),
    zero_height_power hε (by norm_num : (0:ℝ) < 3)] with t ht ht' he z hz
  obtain ⟨h₁,h₂⟩ := zero_center_coords hz
  rw [abs_le] at h₁ h₂
  rcases le_total z.re (3/2) with hx|hx
  · have hh := hT z.im (by linarith) z.re ⟨by linarith,hx⟩
    rw [Complex.re_add_im] at hh
    have hu : log z.im ≤ 2*log t := by
      rw [show (2:ℝ)*log t = log (t^2) by rw [Real.log_pow]; norm_num]
      exact Real.log_le_log (by linarith) (by nlinarith)
    exact hh.trans (Real.exp_le_exp.mpr (by nlinarith))
  · have hh := RiemannZeta.norm_riemannZeta_le_one_add_inv (by linarith : 1 < z.re)
    have h : 1/(z.re-1) ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    exact hh.trans (by linarith)

theorem lh_of_nearby_small (hw : ∀ u : ℝ, 1/2 < u → u < 1 → NearbySmall u) :
    _root_.LindelofHypothesis :=
  lh_of_small_disk (small_disk_edge (fun _ hv hv' => small_disk_of_nearby hw hv hv'))

theorem large_segment_sequence (hn : ¬_root_.LindelofHypothesis) :
    ∃ u a ε : ℝ, 1/2 < u ∧ u < 1 ∧ 0 < a ∧ 0 < ε ∧
      ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∀ n : ℕ, ∀ v : ℝ, |v-t n| ≤ a →
        ¬horizontalSmall u ε v := by
  have hh := mt lh_of_nearby_small hn
  push Not at hh
  obtain ⟨u,hu,hu',hw⟩ := hh
  unfold NearbySmall at hw
  push Not at hw
  obtain ⟨a,ha,ε,hε,he⟩ := hw
  exact ⟨u,a,ε,hu,hu',ha,hε,frequently_iff_seq_forall.mp he⟩

end

end
end MathPapers.LindelofHypothesis
