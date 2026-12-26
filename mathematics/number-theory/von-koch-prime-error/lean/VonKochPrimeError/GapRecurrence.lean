module

public import VonKochPrimeError.GapSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Recurrence of the gap on every sequence of powers

Compactness provides common return times for all the phases.
The return times can be rounded to a log n for any fixed a > 0.
Absolute summability controls the infinitely many frequencies while
the rounding error tends to zero separately at each frequency.
-/

@[expose] public section
open Real Set Filter
open Complex (ZetaZeroIdx zetaZeroVal)
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

theorem phase_return {ι : Type*} [Countable ι] (γ : ι → ℝ) :
    ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧
      ∀ i, Tendsto (fun n => phase (γ i) (T n)) atTop (𝓝 1) := by
  let f (n : ℕ) (i : ι) := Circle.exp (γ i * n)
  obtain ⟨z,φ,hφ,h⟩ := CompactSpace.tendsto_subseq f
  let k (n : ℕ) := φ n + n
  let T (n : ℕ) := (φ (k n):ℝ) - φ n
  have hk : Tendsto k atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n (φ n)) tendsto_id
  have ht (n : ℕ) : (n:ℝ) ≤ T n := by
    have hh : φ n + n ≤ φ (k n) := hφ.id_le (k n)
    rw [show T n = (φ (k n):ℝ) - φ n from rfl,le_sub_iff_add_le,add_comm]
    exact_mod_cast hh
  refine ⟨T,tendsto_atTop_mono ht tendsto_natCast_atTop_atTop,fun i => ?_⟩
  have hi : Tendsto (fun n => phase (γ i) (φ n)) atTop (𝓝 (z i : ℂ)) := by
    have he := (show Continuous (fun w : Circle => (w:ℂ)) by fun_prop).tendsto (z i)
    simpa only [Function.comp_def,f,Circle.coe_exp,phase] using he.comp (tendsto_pi_nhds.mp h i)
  have he := (hi.comp hk).div hi (Circle.coe_ne_zero _)
  rw [div_self (Circle.coe_ne_zero _)] at he
  simp_rw [T,phase_sub]
  exact he

theorem profile_tendsto {α : Type*} {l : Filter α} {f : α → ℝ} {t P : ℝ} (hp : 0 ≤ P)
    (h : ∀ i : ZetaZeroIdx,
      Tendsto (fun n => phase (ordinate i) (f n)) l (𝓝 (phase (ordinate i) t))) :
    Tendsto (fun n => profile P (f n)) l (𝓝 (profile P t)) := by
  have he := tendsto_tsum_of_dominated_convergence
    (f := fun n i => gapCoeff P i * phase (ordinate i) (f n))
    (g := fun i => gapCoeff P i * phase (ordinate i) t)
    (gapCoeff_summable hp) (fun i => (h i).const_mul _) (Eventually.of_forall
      (fun _ _ => by rw [norm_mul,phase_norm,mul_one]))
  have hu := he.const_add (baseLevel P:ℂ)
  simp_rw [← profile_series hp] at hu
  exact Complex.continuous_re.continuousAt.tendsto.comp hu

def powerIndex (a t : ℝ) : ℕ := ⌊exp (t/a)⌋₊

lemma powerIndex_tendsto {a : ℝ} (ha : 0 < a) : Tendsto (powerIndex a) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_exp_atTop.comp (tendsto_id.atTop_div_const ha))

lemma rounding_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t => a * log (powerIndex a t) - t) atTop (𝓝 0) := by
  have he : Tendsto (fun t : ℝ => exp (-(1/a)*t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos (one_div_pos.mpr ha)))
  have hh := he.const_mul (2*a)
  rw [mul_zero] at hh
  apply squeeze_zero_norm' _ hh
  filter_upwards [(tendsto_exp_atTop.comp (tendsto_id.atTop_div_const ha)).eventually
    (eventually_ge_atTop 2)] with t ht
  rw [Real.norm_eq_abs]
  exact round_power ha ht

def powerGap (q a : ℝ) (n : ℕ) : ℝ :=
  √((n:ℝ)^a) * (log q - primeSum q ((n:ℝ)^a))

lemma powerGap_eq {q a : ℝ} (hq : 1 < q) :
    powerGap q a =ᶠ[atTop] fun n : ℕ => scaled (log q) (a * log n) := by
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [powerGap,← scaled_log hq (by positivity),log_rpow hn']

/-- A common sequence of indices for every positive period. No
independence of the ordinates over the rationals is required. -/
theorem power_return (rh : RiemannHypothesis) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ ∀ q : ℝ, 1 < q →
      Tendsto (fun j => powerGap q a (n j)) atTop (𝓝 (profile (log q) t)) := by
  let _ := countable_indices
  obtain ⟨T,hT,h⟩ := phase_return ordinate
  let y (j : ℕ) := T j + t
  let n (j : ℕ) := powerIndex a (y j)
  let u (j : ℕ) := a * log (n j)
  have hy : Tendsto y atTop atTop := tendsto_atTop.2 fun b =>
    (hT.eventually (eventually_ge_atTop (b-t))).mono fun j hj => (sub_le_iff_le_add).mp hj
  have hn : Tendsto n atTop atTop := (powerIndex_tendsto ha).comp hy
  have hu : Tendsto u atTop atTop := (power_tendsto ha).comp hn
  have ht : Tendsto (fun j => u j - y j) atTop (𝓝 0) := (rounding_zero ha).comp hy
  have hh (i : ZetaZeroIdx) :
      Tendsto (fun j => phase (ordinate i) (u j)) atTop (𝓝 (phase (ordinate i) t)) := by
    have hl := ((phase_continuous (ordinate i)).tendsto 0).comp ht
    have hr := ((h i).mul_const (phase (ordinate i) t)).mul hl
    have hz : phase (ordinate i) 0 = 1 := by simp [phase]
    rw [one_mul,hz,mul_one] at hr
    refine hr.congr' (Eventually.of_forall fun j => ?_)
    rw [Function.comp_apply,← phase_add,← phase_add]
    unfold y
    ring_nf
  refine ⟨n,hn,fun q hq => ?_⟩
  have hp := log_pos hq
  have hg := ((gap_tends_zero rh hp).comp hu).add (profile_tendsto hp.le hh)
  rw [zero_add] at hg
  refine hg.congr' ?_
  filter_upwards [hn.eventually (powerGap_eq (a := a) hq)] with j hj
  rw [Function.comp_apply,sub_add_cancel,hj]

end
end MathPapers.VonKochPrimeError.Single
