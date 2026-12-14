module

public import VonKochPrimeError.SingleMesh

/-!
# One observation at each real power of an integer

The exponent a is arbitrary and fixed. Rounding exp(t/a) down gives
exponent 1/a for the mesh. No uniformity in a is required.
-/

@[expose] public section
open Real Set Filter
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

/-- Rounding in the logarithmic variable, with an explicit constant. -/
theorem round_power {a t : ℝ} (ha : 0 < a) (ht : 2 ≤ exp (t/a)) :
    |a * log ⌊exp (t/a)⌋₊ - t| ≤ (2*a) * exp (-(1/a)*t) := by
  let y := exp (t/a)
  let n : ℝ := ⌊y⌋₊
  have hy : 2 ≤ y := ht
  have hy₀ : 0 < y := by linarith
  have hn : n ≤ y := Nat.floor_le hy₀.le
  have hu : y < n+1 := Nat.lt_floor_add_one y
  have hn₀ : 0 < n := by linarith
  have hl : log y - log n ≤ 2/y := by
    rw [← log_div hy₀.ne' hn₀.ne']
    refine (log_le_sub_one_of_pos (div_pos hy₀ hn₀)).trans ?_
    field_simp
    nlinarith
  have he : exp (-(1/a)*t) = 1/y := by
    rw [neg_mul,exp_neg,one_div y,show 1/a*t = t/a by ring]
  have hi : t = a * log y := by
    unfold y
    rw [log_exp]
    field_simp
  change |a * log n - t| ≤ _
  rw [he,hi,abs_of_nonpos (sub_nonpos.mpr (mul_le_mul_of_nonneg_left
    (log_le_log hn₀ hn) ha.le))]
  simp only [div_eq_mul_inv] at hl ⊢
  linarith [mul_le_mul_of_nonneg_left hl ha.le]

private lemma round_eventually {a : ℝ} (ha : 0 < a) {p : ℕ → Prop}
    (h : ∀ᶠ n : ℕ in atTop, p n) :
    ∀ᶠ t : ℝ in atTop, ∃ n : ℕ,
      |a*log n - t| ≤ (2*a) * exp (-(1/a)*t) ∧ p n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have ht : Tendsto (fun t : ℝ => exp (t/a)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.atTop_div_const ha)
  filter_upwards [ht.eventually (eventually_ge_atTop (max 2 (N:ℝ)))] with t h'
  exact ⟨⌊exp (t/a)⌋₊,round_power ha (le_of_max_le_left h'),hN _ (Nat.le_floor
    (le_of_max_le_right h'))⟩

lemma power_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ => a * log n) atTop atTop :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop ha

/-- One sign on the sequence x = n^a, even for arbitrarily large a. -/
theorem power_sign_iff_rh {P a : ℝ} (hp : 0 < P) (ha : 0 < a) :
    (∀ᶠ n : ℕ in atTop, sample P (a * log n) ≤ P) ↔ RiemannHypothesis := by
  refine ⟨fun h => (sign_mesh_iff_rh hp (one_div_pos.mpr ha)).mp ⟨2*a,by positivity,?_⟩,
    fun rh => (power_tendsto ha).eventually ((sign_iff_rh hp).mpr rh)⟩
  filter_upwards [round_eventually ha h] with t ht
  obtain ⟨n,hn,hs⟩ := ht
  exact ⟨_,hn,hs⟩

/-- Equality of the exponent in the sampled bound and the line of
zero exclusion. This includes the critical exponent. -/
theorem power_iff_quasi {P a β : ℝ} (hp : 0 < P) (ha : 0 < a)
    (hl : 1/2 ≤ β) (hr : β < 1) :
    (∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      sample P (a*log n) ≤ P + B * exp ((β-1)*(a*log n))) ↔
      QuasiRiemannHypothesis β := by
  constructor
  · rintro ⟨B,hB,h⟩
    refine (mesh_iff_quasi hp (one_div_pos.mpr ha) hl hr).mp
      ⟨2*a,B*exp (1-β),by positivity,by positivity,?_⟩
    filter_upwards [round_eventually ha h,eventually_ge_atTop
      (log (2*a)/(1/a))] with t ht ht'
    obtain ⟨n,hn,hs⟩ := ht
    have hc : 2*a * exp (-(1/a)*t) ≤ 1 := by
      nth_rw 1 [← exp_log (by positivity : 0 < 2*a)]
      rw [← exp_add,exp_le_one_iff]
      linarith [(div_le_iff₀ (one_div_pos.mpr ha)).mp ht']
    refine ⟨_,hn,hs.trans (add_le_add_right ?_ P)⟩
    rw [mul_assoc,← exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hB.le
    have hv := (abs_le.mp (hn.trans hc)).1
    nlinarith
  · intro h
    obtain ⟨C,hC,hc⟩ := strip_sample
    refine ⟨C*P*exp ((1-β)*P),by positivity,?_⟩
    filter_upwards [(power_tendsto ha).eventually
      (eventually_ge_atTop (log 200000000 + P))] with n hn
    have he : 200000000 ≤ exp (a*log n-P) := by
      change log 200000000 + P ≤ a * log n at hn
      exact (log_le_iff_le_exp (by norm_num : (0:ℝ) < 200000000)).mp (by linarith)
    rw [mul_assoc (C*P),← exp_add,show (1-β)*P+(β-1)*(a*log n) = (β-1)*(a*log n-P) by ring]
    linarith [(abs_le.mp (hc β hl hr.le h P _ hp.le he)).2]

end
end MathPapers.VonKochPrimeError.Single
