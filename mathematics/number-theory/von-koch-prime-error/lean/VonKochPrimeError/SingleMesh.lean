module

public import VonKochPrimeError.SingleStrip

/-!
# Sampling a single window on a sparse mesh

A zero-free strip controls the variation between observations. This
recovers a wider strip from the one-sided estimate. Each step gains the
mesh exponent until the target line is reached. The starting line has
real part one and requires no prime number theorem.
-/

@[expose] public section
open Real Set Filter
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

/-- At every large logarithmic time t there is at least one nearby
observation satisfying the one-sided estimate at exponent β. -/
def Mesh (P β δ : ℝ) : Prop :=
  ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧ ∀ᶠ t : ℝ in atTop, ∃ s : ℝ,
    |s-t| ≤ A * exp (-δ*t) ∧ sample P s ≤ P + B * exp ((β-1)*t)

/-- A weak sign at one point of every short interval. -/
def SignMesh (P δ : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ᶠ t : ℝ in atTop, ∃ s : ℝ,
    |s-t| ≤ A * exp (-δ*t) ∧ sample P s ≤ P

lemma SignMesh.mesh {P δ : ℝ} (h : SignMesh P δ) (β : ℝ) : Mesh P β δ := by
  obtain ⟨A,hA,h⟩ := h
  exact ⟨A,0,hA,le_rfl,by simpa using h⟩

theorem mesh_of_quasi {P β : ℝ} (hp : 0 < P) (hl : 1/2 ≤ β) (hr : β ≤ 1)
    (h : QuasiRiemannHypothesis β) (δ : ℝ) : Mesh P β δ := by
  obtain ⟨C,hC,hc⟩ := strip_sample
  refine ⟨1,C * P * exp ((β-1)*(-P)),one_pos,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (log 200000000 + P)] with t ht
  have he : 200000000 ≤ exp (t-P) :=
    (log_le_iff_le_exp (by norm_num : (0:ℝ) < 200000000)).mp (by linarith)
  refine ⟨t,by rw [sub_self,abs_zero]; positivity,?_⟩
  have hh := (abs_le.mp (hc β hl hr h P t hp.le he)).2
  rw [mul_assoc (C*P),← exp_add,show (β-1)*-P + (β-1)*t = (β-1)*(t-P) by ring]
  linarith

/-- The factor on the right depends on P and the known line, and is
independent of both the observation times and the target exponent. -/
theorem local_change {P γ : ℝ} (hp : 0 < P) (hl : 1/2 ≤ γ) (hr : γ ≤ 1)
    (h : QuasiRiemannHypothesis γ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, |s-t| ≤ 1 →
      |sample P t - sample P s| ≤ D * exp ((γ-1)*t) * |s-t| := by
  obtain ⟨C,hC,hc⟩ := strip_control
  refine ⟨2*C*exp ((γ-1)*(-P-1)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (log 200000000 + P + 1)] with t ht
  intro s hs
  obtain ⟨hs₁,hs₂⟩ := abs_le.mp hs
  have ha : 200000000 ≤ exp (t-P-1) :=
    (log_le_iff_le_exp (by norm_num : (0:ℝ) < 200000000)).mp (by linarith)
  have h₁ := hc γ hl hr h (t-P-1) ha s t (by linarith) (by linarith)
  have h₂ := hc γ hl hr h (t-P-1) ha (s-P) (t-P) (by linarith) (by linarith)
  rw [sub_sub_sub_cancel_right] at h₂
  have he : sample P t - sample P s =
      (residual s - residual t) - (residual (s-P) - residual (t-P)) := by
    linarith [residual_sub P t,residual_sub P s]
  rw [he,mul_assoc (2*C),← exp_add,show (γ-1)*(-P-1) + (γ-1)*t = (γ-1)*(t-P-1) by ring]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

/-- Each iteration gains the full mesh exponent, with a final step
that stops exactly at the requested line. -/
theorem mesh_step {P β γ δ : ℝ} (hp : 0 < P) (hd : 0 < δ)
    (hb : 1/2 ≤ β) (hb' : β < 1) (hm : Mesh P β δ)
    (hl : 1/2 ≤ γ) (hr : γ ≤ 1) (h : QuasiRiemannHypothesis γ) :
    QuasiRiemannHypothesis (max β (γ-δ)) := by
  obtain ⟨A,B,hA,hB,hm⟩ := hm
  obtain ⟨D,hD,hc⟩ := local_change hp hl hr h
  let η := max β (γ-δ)
  have hη : β ≤ η := le_max_left ..
  have hη' : γ-δ ≤ η := le_max_right ..
  have hu : η < 1 := max_lt hb' (by linarith)
  have htest : ∀ᶠ t : ℝ in atTop,
      sample P t ≤ P + (B+D*A) * exp (-(1-η)*t) := by
    filter_upwards [hm,hc,eventually_ge_atTop 0,eventually_ge_atTop (log A / δ)]
      with t ht hc ht₀ ht'
    obtain ⟨s,hs,hh⟩ := ht
    have ha : A * exp (-δ*t) ≤ 1 := by
      nth_rw 1 [← exp_log hA]
      rw [← exp_add,exp_le_one_iff]
      linarith [(div_le_iff₀ hd).mp ht']
    have hv := (abs_le.mp (hc s (hs.trans ha))).2.trans
      (mul_le_mul_of_nonneg_left hs (by positivity))
    have he : D * exp ((γ-1)*t) * (A * exp (-δ*t)) =
        D*A * exp ((γ-δ-1)*t) := by
      rw [mul_mul_mul_comm,← exp_add]
      congr 2
      ring
    rw [he] at hv
    have h₁ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (sub_le_sub hη (le_refl 1)) ht₀)) hB
    have h₂ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (sub_le_sub hη' (le_refl 1)) ht₀)) (mul_pos hD hA).le
    rw [neg_sub]
    linarith
  intro z _ hz he
  by_contra! hh
  exact zero_free hp (sub_pos.mpr hu) (by linarith) htest (by linarith : 1-(1-η) < z.re) hz he

theorem mesh_iterate {P β δ : ℝ} (hp : 0 < P) (hd : 0 < δ)
    (hb : 1/2 ≤ β) (hb' : β < 1) (hm : Mesh P β δ) (n : ℕ) :
    QuasiRiemannHypothesis (max β (1-n*δ)) := by
  induction n with
  | zero => simp [max_eq_right hb'.le]
  | succ n ih =>
    have hx : 1/2 ≤ max β (1-n*δ) := hb.trans (le_max_left ..)
    have hy : max β (1-n*δ) ≤ 1 := max_le hb'.le (sub_le_self _ (by positivity))
    have hg := mesh_step hp hd hb hb' hm hx hy ih
    rw [← max_sub_sub_right,← max_assoc,max_eq_left (sub_le_self β hd.le)] at hg
    push_cast
    rwa [show 1-((n:ℝ)+1)*δ = 1-n*δ-δ by ring]

theorem mesh_iff_quasi {P β δ : ℝ} (hp : 0 < P) (hd : 0 < δ)
    (hb : 1/2 ≤ β) (hb' : β < 1) :
    Mesh P β δ ↔ QuasiRiemannHypothesis β := by
  refine ⟨fun hm => ?_,fun h => mesh_of_quasi hp hb hb'.le h δ⟩
  obtain ⟨n,hn⟩ := exists_nat_gt ((1-β)/δ)
  have he : 1-n*δ ≤ β := by linarith [(div_lt_iff₀ hd).mp hn]
  simpa only [max_eq_left he] using mesh_iterate hp hd hb hb' hm n

theorem sign_mesh_iff_rh {P δ : ℝ} (hp : 0 < P) (hd : 0 < δ) :
    SignMesh P δ ↔ RiemannHypothesis := by
  refine ⟨fun h => quasiRiemannHypothesis_half_iff.mp
    ((mesh_iff_quasi hp hd le_rfl (by norm_num)).mp (h.mesh _)),fun rh => ⟨1,one_pos,?_⟩⟩
  filter_upwards [(sign_iff_rh hp).mpr rh] with t ht
  exact ⟨t,by rw [sub_self,abs_zero]; positivity,ht⟩

end
end MathPapers.VonKochPrimeError.Single
