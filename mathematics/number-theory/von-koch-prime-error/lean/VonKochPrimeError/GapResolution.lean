module

public import VonKochPrimeError.GapGrid

/-!
# Frequency resolution

The bound keeps a possible small distance to the nearest distinct
ordinate visible. Existence of a positive distance at every fixed
frequency follows from local finiteness. There is no uniform
spacing hypothesis on the zeros.
-/

@[expose] public section
open Real Set Filter
open Complex (ZetaZeroIdx zetaZeroVal)
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

def Separated (w d : ℝ) : Prop :=
  ∀ i : ZetaZeroIdx, ordinate i ≠ w → d ≤ |ordinate i - w|

theorem isolated (w : ℝ) : ∃ d : ℝ, 0 < d ∧ Separated w d := by
  let S := {i : ZetaZeroIdx | ordinate i ≠ w ∧ |ordinate i - w| < 1}
  have hf : S.Finite := by
    refine (Complex.finite_zetaZeroIdx_norm_le (2+|w|)).subset ?_
    intro i hi
    have hr := Complex.zetaZeroVal_mem_criticalStrip i
    have hh := (abs_sub_abs_le_abs_sub (ordinate i) w).trans hi.2.le
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [abs_of_pos hr.1]
    unfold ordinate at hh
    linarith [hr.2.1]
  by_cases hs : S.Nonempty
  · obtain ⟨i,hi,hl⟩ := hf.exists_minimalFor (fun i => |ordinate i-w|) S hs
    refine ⟨|ordinate i - w|,abs_pos.mpr (sub_ne_zero.mpr hi.1),fun j hj => ?_⟩
    by_cases h : |ordinate j - w| ≤ |ordinate i - w|
    · exact hl (show j ∈ S from ⟨hj,h.trans_lt hi.2⟩) h
    · exact (not_le.mp h).le
  · exact ⟨1,one_pos,fun i hi => not_lt.mp (fun h => hs ⟨i,hi,h⟩)⟩

theorem mass_bound (rh : RiemannHypothesis) {P : ℝ} (hp : 0 ≤ P) :
    (∑' i, ‖gapCoeff P i‖) ≤ heightBound P := by
  have he : 0 ≤ exp (P/2)-1 := sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
  have h (i : ZetaZeroIdx) : ‖gapCoeff P i‖ ≤
      (4*(exp (P/2)-1)) * (‖zetaZeroVal i‖^2)⁻¹ := by
    rw [gapCoeff,norm_mul,norm_mul,Complex.norm_ofNat]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (waveCoeff_norm i) (by norm_num))
      (factor_bound hp _) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  refine ((gapCoeff_summable hp).tsum_le_tsum h
    (Complex.summable_zetaZeroVal_inv_norm_sq.mul_left _)).trans_eq ?_
  rw [tsum_mul_left,zero_square_mass rh,heightBound]
  ring

theorem frequency_error (rh : RiemannHypothesis) {P T w d : ℝ} (hp : 0 ≤ P) (ht : 0 < T)
    (hd : 0 < d) (hs : Separated w d) :
    ‖fourier (centered P) w T - atom P w‖ ≤ (2/d/T) * heightBound P := by
  let F (i : ZetaZeroIdx) := gapCoeff P i * phaseMean (ordinate i - w) T
  let A (i : ZetaZeroIdx) := if ordinate i = w then gapCoeff P i else 0
  have hf : Summable F := Summable.of_norm_bounded (gapCoeff_summable hp) (by
    intro i
    unfold F
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (phaseMean_bound _ _))
  have ha : Summable A := atom_summable hp w
  have he (i : ZetaZeroIdx) : ‖F i - A i‖ ≤ 2/d/T * ‖gapCoeff P i‖ := by
    by_cases h : ordinate i = w
    · simp [F,A,h,phaseMean_zero]
      positivity
    · unfold F A
      rw [ite_eq_right h,sub_zero,norm_mul,mul_comm _ ‖gapCoeff P i‖]
      refine mul_le_mul_of_nonneg_left ((phaseMean_decay (sub_ne_zero.mpr h) ht).trans ?_)
        (norm_nonneg _)
      gcongr
      exact hs i h
  rw [fourier_series hp,atom,← hf.tsum_sub ha]
  refine (norm_tsum_le_tsum_norm (hf.sub ha).norm).trans
    (((hf.sub ha).norm.tsum_le_tsum he ((gapCoeff_summable hp).mul_left _)).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (mass_bound rh hp) (by positivity)

def resolution (P w d : ℝ) : ℝ :=
  slopeBound P + heightBound P * |w| + 2/d * heightBound P

theorem grid_error (rh : RiemannHypothesis) {P w d : ℝ} {n : ℕ} (hp : 0 ≤ P)
    (hn : 0 < n) (hd : 0 < d) (hs : Separated w d) :
    ‖project (centered P) w n (n^2) - atom P w‖ ≤ resolution P w d / n := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (fourier (centered P) w n) _).trans
    ((add_le_add (project_integral rh hp (Nat.cast_nonneg n)
      (by positivity : 0 < n^2) w) (frequency_error rh hp (by positivity) hd hs)).trans_eq ?_)
  push_cast
  unfold resolution
  field_simp

end
end MathPapers.VonKochPrimeError.Single
