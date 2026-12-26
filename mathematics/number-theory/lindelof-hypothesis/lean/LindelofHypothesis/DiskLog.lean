module

public import PaperLib.NumberTheory.RiemannHypothesis.ConditionalBounds
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.BranchLogRoot

/-! # Growth of a nonvanishing analytic function on concentric disks -/

@[expose] public section
open Real Set Filter Metric Finset
open scoped Topology ComplexConjugate
namespace MathPapers.LindelofHypothesis
noncomputable section

section
variable {f : ℂ → ℂ} {c z : ℂ} {R r : ℝ}

theorem interior_maximum (hf : DifferentiableOn ℂ f (ball c R)) (hr : 0 < r)
    (hrR : r < R) {M : ℝ} (hb : ∀ z ∈ sphere c r, ‖f z‖ ≤ M)
    (hz : z ∈ closedBall c r) : ‖f z‖ ≤ M := by
  have hd : DifferentiableOn ℂ f (closure (ball c r)) := by
    rw [closure_ball c hr.ne']
    exact hf.mono (closedBall_subset_ball hrR)
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd.diffContOnCl
  · rwa [frontier_ball c hr.ne']
  · rwa [closure_ball c hr.ne']

end

section
variable {f : ℂ → ℂ} {c : ℂ} {r v B b T : ℝ}

theorem disk_logarithm (hr : 0 < r) (ht : 0 < T)
    (hf : DifferentiableOn ℂ f (ball c r)) (hn : ∀ z ∈ ball c r, f z ≠ 0) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 r) ∧ F 0 = 0 ∧
      ∀ z ∈ ball c r, (F (z-c)).re*T = log ‖f z‖ - log ‖f c‖ := by
  have hc : c ∈ ball c r := mem_ball_self hr
  have hsc : IsSimplyConnected (ball c r) := by
    have := (convex_ball c r).contractibleSpace ⟨c,hc⟩
    exact SimplyConnectedSpace.ofContractible _
  obtain ⟨L,hL,hg⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball hf
    (by rintro ⟨x,hx,h⟩; exact hn x hx h)
  have he (z : ℂ) (hz : z ∈ ball c r) : log ‖f z‖ = (L z).re := by
    rw [← hg hz,Function.comp_apply,Complex.norm_exp,Real.log_exp]
  let F := fun w => (L (w+c) - L c) / (T:ℂ)
  have hd : DifferentiableOn ℂ (fun w => L (w+c)) (ball 0 r) := by
    apply hL.comp (f := fun w => w+c) (by fun_prop)
    intro w hw
    simpa [mem_ball,dist_eq_norm] using hw
  refine ⟨F,(hd.sub_const _).div_const _,by simp [F],fun z hz => ?_⟩
  rw [he z hz,he c hc]
  simp only [F,sub_add_cancel,Complex.div_ofReal_re,Complex.sub_re,div_mul_cancel₀ _ ht.ne']

theorem disk_bc (hf : DifferentiableOn ℂ f (ball 0 r)) (hf₀ : f 0 = 0)
    (hb : 0 < b) (hu : ∀ z ∈ ball 0 r, (f z).re ≤ b)
    (hv : 0 < v) (hr : v < r) {z : ℂ} (hz : z ∈ sphere 0 v) :
    ‖f z‖ ≤ 2*b*v/(r-v) := by
  have hm := Complex.borelCaratheodory hb hf (fun z hz => hu z hz) (hv.trans hr)
    (show z ∈ ball 0 r from mem_ball.mpr ((mem_sphere.mp hz).trans_lt hr))
  rw [mem_sphere,dist_zero_right] at hz
  simpa only [hz,hf₀,norm_zero,zero_mul,zero_div,add_zero] using hm

theorem disk_interpolate (hf : DifferentiableOn ℂ f (ball 0 r)) (hf₀ : f 0 = 0)
    (hb : 0 < b) (hB : 0 < B) (hi : ∀ z ∈ ball 0 (1/2), (f z).re ≤ 2*b)
    (hu : ∀ z ∈ ball 0 r, (f z).re ≤ 2*B) (hv : 1 ≤ v) (hr : v < r) :
    let w := (v+r)/2
    let a := log (v/(1/4)) / log (w/(1/4))
    ∀ z ∈ closedBall (0:ℂ) v, ‖f z‖ ≤ (4*b)^(1-a) * (4*B*w/(r-w))^a := by
  let w := (v+r)/2
  have hw : v < w := by unfold w; linarith
  have hw' : w < r := by unfold w; linarith
  have hm (z : ℂ) (hz : z ∈ sphere 0 (1/4)) : ‖f z‖ ≤ 4*b := by
    exact (disk_bc (hf.mono (ball_subset_ball (by linarith))) hf₀ (by positivity)
      hi (by norm_num) (by norm_num) hz).trans_eq (by ring)
  have hn (z : ℂ) (hz : z ∈ sphere 0 w) : ‖f z‖ ≤ 4*B*w/(r-w) := by
    exact (disk_bc hf hf₀ (by positivity) hu (by linarith) hw' hz).trans_eq (by ring)
  intro w' a z hz
  apply interior_maximum hf (by linarith) hr _ hz
  intro u hu'
  refine Complex.norm_le_interp_of_annulus (by norm_num : (0:ℝ) < 1/4) (by linarith) hw
    (hf.mono ?_) (hf.continuousOn.mono ?_) hm hn hu'
  · intro z hz
    exact mem_ball.mpr (by rw [dist_eq_norm]; exact hz.2.trans hw')
  · intro z hz
    exact mem_ball.mpr (by rw [dist_eq_norm]; exact hz.2.trans_lt hw')

end

section
variable {f : ℂ → ℂ} {c : ℂ} {r v B b T ε : ℝ}

theorem disk_threshold (hv : 1 ≤ v) (hr : v < r) (hB : 0 < B) (hε : 0 < ε) :
    let w := (v+r)/2
    let a := log (v/(1/4)) / log (w/(1/4))
    ∃ b : ℝ, 0 < b ∧ b ≤ B ∧ b+(4*b)^(1-a) * (4*B*w/(r-w))^a ≤ ε := by
  intro w a
  have hw : v < w := by unfold w; linarith
  have hv' : 1 < v/(1/4) := by linarith
  have hw' : v/(1/4) < w/(1/4) := by linarith
  have ha : 0 < 1-a := sub_pos.mpr ((div_lt_one (log_pos (hv'.trans hw'))).mpr
    (log_lt_log (by linarith) hw'))
  let F : ℝ → ℝ := fun x => x+(4*x)^(1-a)*(4*B*w/(r-w))^a
  have hc : Continuous F :=
    continuous_id.add (((Real.continuous_rpow_const ha.le).comp
      (continuous_const.mul continuous_id)).mul continuous_const)
  have he : F 0 < ε := by simpa [F,Real.zero_rpow ha.ne'] using hε
  have ht := (hc.continuousAt (x := 0)).eventually (gt_mem_nhds he)
  have hu : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Set.Ioi (0:ℝ) ∧ x < B ∧ F x < ε :=
    (eventually_mem_nhdsWithin).and ((Filter.Eventually.and (gt_mem_nhds hB) ht).filter_mono nhdsWithin_le_nhds)
  obtain ⟨x,hx,hx',hx''⟩ := hu.exists
  exact ⟨x,hx,hx'.le,hx''.le⟩

theorem disk_propagation (hv : 1 ≤ v) (hr : v < r) (hB : 0 < B) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ {f : ℂ → ℂ} {c : ℂ} {T : ℝ},
      0 < T → DifferentiableOn ℂ f (ball c r) → (∀ z ∈ ball c r, f z ≠ 0) →
      (∀ z ∈ ball c r, ‖f z‖ ≤ exp (B*T)) → (∀ z ∈ ball c (1/2), ‖f z‖ ≤ exp (b*T)) →
      exp (-(b*T)) ≤ ‖f c‖ → ∀ z ∈ closedBall c v, ‖f z‖ ≤ exp (ε*T) := by
  obtain ⟨b,hb,hb',ha⟩ := disk_threshold hv hr hB hε
  refine ⟨b,hb,?_⟩
  intro f c T ht hf hn hu hi hc z hz
  obtain ⟨F,hF,hF₀,he⟩ := disk_logarithm (by linarith) ht hf hn
  have hm {x : ℂ} {d : ℝ} (hx : x ∈ ball c r) (hd : b ≤ d) (hg : ‖f x‖ ≤ exp (d*T)) :
      (F (x-c)).re ≤ 2*d := by
    apply (mul_le_mul_iff_left₀ ht).mp
    rw [he x hx]
    have h₁ := (Real.log_le_iff_le_exp (norm_pos_iff.mpr (hn x hx))).mpr hg
    have h₂ := Real.log_le_log (Real.exp_pos _) hc
    rw [Real.log_exp] at h₂
    nlinarith
  have h₁ (x : ℂ) (hx : x ∈ ball 0 (1/2)) : (F x).re ≤ 2*b := by
    have hx' : x+c ∈ ball c (1/2) := by simpa [mem_ball,dist_eq_norm] using hx
    simpa using hm (ball_subset_ball (by linarith) hx') le_rfl (hi (x+c) hx')
  have h₂ (x : ℂ) (hx : x ∈ ball 0 r) : (F x).re ≤ 2*B := by
    have hx' : x+c ∈ ball c r := by simpa [mem_ball,dist_eq_norm] using hx
    simpa using hm hx' hb' (hu (x+c) hx')
  have h₃ := disk_interpolate hF hF₀ hb hB h₁ h₂ hv hr (z-c)
    (by simpa [mem_closedBall,dist_eq_norm] using hz)
  have h₄ := (Complex.re_le_norm _).trans h₃
  have hzc : z ∈ ball c r := closedBall_subset_ball hr hz
  have h₅ := (Real.log_le_iff_le_exp (norm_pos_iff.mpr
    (hn c (mem_ball_self (by linarith))))).mpr (hi c (mem_ball_self (by norm_num)))
  rw [← Real.log_le_iff_le_exp (norm_pos_iff.mpr (hn z hzc))]
  have hh := mul_le_mul_of_nonneg_right ((add_le_add_right h₄ b).trans ha) ht.le
  rw [add_mul,he z hzc] at hh
  linarith

end

end
end MathPapers.LindelofHypothesis
