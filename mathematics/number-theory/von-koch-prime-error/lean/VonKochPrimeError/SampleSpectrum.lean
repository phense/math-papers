module

public import VonKochPrimeError.GapResolution

/-!
# Recovering zeros from finitely many prime samples per block

Every block uses the same fixed power and dilation. The estimates
separate errors in the supplied values from the three mathematical
costs of rounding, discretization and frequency resolution.
-/

@[expose] public section
open Real Set Filter
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

def powerValues (q a : ℝ) (k : ℕ) : ℝ := primeSum q ((k:ℝ)^a)

def signal (q a : ℝ) (U : ℕ → ℝ) (t : ℝ) : ℂ :=
  let k := powerIndex a t
  ((√((k:ℝ)^a) * (log q - U k) - baseLevel (log q) : ℝ):ℂ)

/-- A finite sum from the data alone, with no reference to the zeros. -/
def measurement (q a : ℝ) (U : ℕ → ℝ) (w : ℝ) (n : ℕ) : ℂ :=
  project (signal q a U) w n (n^2)

def discrepancy (q a : ℝ) (U : ℕ → ℝ) (k : ℕ) : ℝ :=
  √((k:ℝ)^a) * |U k - powerValues q a k|

def noise (q a : ℝ) (U : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((n^2:ℕ):ℝ)⁻¹ * ∑ j ∈ Finset.range (n^2),
    discrepancy q a U (powerIndex a (gridTime n (n^2) j))

def roundCost (P a : ℝ) : ℝ := 24*cube P + 2*a^2*slopeBound P

lemma roundCost_pos {P a : ℝ} (hp : 0 < P) : 0 < roundCost P a := by
  have := cube_pos hp
  have := slopeBound_pos P
  unfold roundCost
  positivity

private lemma exp_recip {x : ℝ} (hx : 0 < x) : exp (-x) ≤ 1/x := by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le hx (by linarith [add_one_le_exp x])

variable {q a : ℝ} {U : ℕ → ℝ}

theorem rounding_error (rh : RiemannHypothesis) (hq : 1 < q) (ha : 0 < a) :
    ∀ᶠ t : ℝ in atTop,
      ‖signal q a (powerValues q a) t - centered (log q) t‖ ≤ roundCost (log q) a / t := by
  let P := log q
  let y (t : ℝ) := a * log (powerIndex a t)
  have hp := log_pos hq
  obtain ⟨T,ht⟩ := gap_squeeze rh
  have hy : Tendsto y atTop atTop := (power_tendsto ha).comp (powerIndex_tendsto ha)
  filter_upwards [hy.eventually (eventually_ge_atTop (T+P)),eventually_ge_atTop 2,
    (rounding_zero ha).eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0)),
    (powerIndex_tendsto ha).eventually (powerGap_eq (a := a) hq),
    (tendsto_exp_atTop.comp (tendsto_id.atTop_div_const ha)).eventually
      (eventually_ge_atTop 2)] with t hT ht₂ hy₁ he ht₁
  have ht₀ : 0 < t := by linarith
  have hl : t/2 ≤ y t := by change -1 < y t - t at hy₁; linarith
  have hg := ht P (y t) hp (by linarith)
  have h₁ : exp (-(1/6)*y t) ≤ 12/t := by
    refine (exp_le_exp.mpr (by linarith : -(1/6)*y t ≤ -(t/12))).trans ?_
    exact (exp_recip (by positivity : 0 < t/12)).trans_eq (by ring)
  have h₂ : |y t - t| ≤ (2*a)*(a/t) := by
    refine (round_power ha ht₁).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [id_eq,neg_mul,show 1/a*t = t/a by ring]
    exact (exp_recip (div_pos ht₀ ha)).trans_eq (by rw [one_div,inv_div])
  change ‖((powerGap q a (powerIndex a t) - baseLevel P : ℝ):ℂ) - centered P t‖ ≤ _
  rw [he,centered,Complex.ofReal_sub,sub_sub_sub_cancel_right,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine (abs_sub_le _ (profile P (y t)) _).trans ?_
  rw [abs_of_pos hg.1]
  refine (add_le_add (hg.2.trans (mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (by norm_num) (cube_pos hp).le))) ((profile_lip rh hp.le _ _).trans
      (mul_le_mul_of_nonneg_left h₂ (slopeBound_pos _).le))).trans_eq ?_
  unfold roundCost P
  ring


theorem signal_noise (q a : ℝ) (U : ℕ → ℝ) (t : ℝ) :
    ‖signal q a U t - signal q a (powerValues q a) t‖ =
      discrepancy q a U (powerIndex a t) := by
  unfold signal discrepancy
  dsimp only
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sub_sub_sub_cancel_right,
    ← mul_sub,sub_sub_sub_cancel_left,abs_mul,abs_of_nonneg (sqrt_nonneg _),abs_sub_comm]

theorem measurement_noise (q a : ℝ) (U : ℕ → ℝ) (w : ℝ) (n : ℕ) :
    ‖measurement q a U w n - measurement q a (powerValues q a) w n‖ ≤ noise q a U n := by
  unfold measurement project block noise
  rw [← smul_sub,← Finset.sum_sub_distrib,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (by positivity : 0 ≤ ((n^2:ℕ):ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ ?_) (by positivity)
  intro j hj
  rw [← sub_mul,norm_mul,phase_norm,mul_one,signal_noise]

theorem measurement_error (rh : RiemannHypothesis) (hq : 1 < q) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ (U : ℕ → ℝ) (w d : ℝ), 0 < d → Separated w d →
      ‖measurement q a U w n - atom (log q) w‖ ≤
        noise q a U n + (roundCost (log q) a + resolution (log q) w d) / n := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp (rounding_error rh hq ha)
  have hp := log_pos hq
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T),
    eventually_gt_atTop 0] with n ht' hn U w d hd hs
  have he : ‖measurement q a (powerValues q a) w n - project (centered (log q)) w n (n^2)‖ ≤
      roundCost (log q) a / n := by
    refine project_bound (by positivity) w fun j hj => ?_
    have h := gridTime_ge (Nat.cast_nonneg n) (n^2) j
    exact (ht _ (ht'.trans h)).trans (div_le_div_of_nonneg_left
      (roundCost_pos hp).le (by positivity) h)
  rw [add_div]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
    (measurement_noise q a U w n) ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add he (grid_error rh hp.le hn hd hs))))

theorem measure_limit (rh : RiemannHypothesis) (hq : 1 < q) (ha : 0 < a)
    (hu : Tendsto (noise q a U) atTop (𝓝 0)) (w : ℝ) :
    Tendsto (measurement q a U w) atTop (𝓝 (atom (log q) w)) := by
  obtain ⟨d,hd,hs⟩ := isolated w
  have he := hu.add ((tendsto_const_nhds (x := roundCost (log q) a +
    resolution (log q) w d)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [zero_add] at he
  rw [← tendsto_sub_nhds_zero_iff]
  apply squeeze_zero_norm' _ he
  exact (measurement_error rh hq ha).mono fun n h => h U w d hd hs


theorem noise_limit (ha : 0 < a) (hu : ∀ C : ℝ, 0 < C → Near q a C U) :
    Tendsto (noise q a U) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨T,ht⟩ := eventually_atTop.mp ((powerIndex_tendsto ha).eventually
    (hu (ε/2) (by positivity)))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop T),
    eventually_gt_atTop 0] with n hn hn'
  have he (k : ℕ) : 0 ≤ discrepancy q a U k :=
    mul_nonneg (sqrt_nonneg _) (abs_nonneg _)
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg
    (show 0 ≤ noise q a U n from mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => he _))]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  unfold noise
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (g := fun _ => ε/2) (fun j _ => ht _ (hn.trans
      (gridTime_ge (Nat.cast_nonneg n) (n^2) j)))) (by positivity)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

lemma exact_noise (q a : ℝ) (n : ℕ) : noise q a (powerValues q a) n = 0 := by
  simp [noise,discrepancy]

theorem detect (rh : RiemannHypothesis) (hq : 1 < q) (ha : 0 < a)
    (hu : Tendsto (noise q a U) atTop (𝓝 0)) (w : ℝ) :
    ¬ Tendsto (measurement q a U w) atTop (𝓝 0) ↔ riemannZeta (1/2+w*Complex.I) = 0 := by
  rw [← atom_iff_zero rh (log_pos hq)]
  have he := measure_limit rh hq ha hu w
  exact not_congr ⟨tendsto_nhds_unique he,fun h => h ▸ he⟩

end
end MathPapers.VonKochPrimeError.Single
