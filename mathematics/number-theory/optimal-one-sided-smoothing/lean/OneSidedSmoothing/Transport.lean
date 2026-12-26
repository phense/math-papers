module

public import OneSidedSmoothing.Budget
public import OneSidedSmoothing.LimitLaw

/-!
# Transport distance controlled by the width and shape penalties
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {μ ν : Measure ℝ} {a b d : ℝ} {p : ℝ → ℝ}

theorem tail_symm (μ ν : Measure ℝ) :
    tailDistance μ ν = tailDistance ν μ := by
  simp only [tailDistance,abs_sub_comm (surv μ _) (surv ν _)]

theorem ordered_distance (hμ : LawAt μ a) (hν : LawAt ν b)
    (h : ∀ x, surv μ x ≤ surv ν x) : tailDistance ν μ = b-a := by
  unfold tailDistance
  simp_rw [abs_of_nonneg (sub_nonneg.mpr (h _))]
  rw [integral_sub hν.surv_integrable hμ.surv_integrable,hν.surv_integral,hμ.surv_integral]

theorem optimizer_mono (hp : Window p) (ha : 0 < a) (hab : a ≤ b) (x : ℝ) :
    surv (optimizer p a) x ≤ surv (optimizer p b) x := by
  have hm := hp.smooth_window.first_pos
  have h := div_pos ha hm
  have h' := div_pos (ha.trans_le hab) hm
  have := hp.smooth_window.at_first.1
  by_cases hx : 0 < x
  · have hs := div_le_div_of_nonneg_right hab hm.le
    rw [optimizer,optimizer,surv_dilate h,surv_dilate h',surv,surv,
      indicator_of_mem (mem_Ioi.mpr (mul_pos (inv_pos.mpr h) hx)),
      indicator_of_mem (mem_Ioi.mpr (mul_pos (inv_pos.mpr h') hx))]
    exact surv_mono (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le h hs |>
      (by simpa only [one_div] using ·)) hx.le)
  · rw [surv_nonpos _ (not_lt.mp hx),surv_nonpos _ (not_lt.mp hx)]

theorem optimizer_distance (hp : Window p) (ha : 0 < a) (hb : 0 < b) :
    tailDistance (optimizer p a) (optimizer p b) = |a-b| := by
  have h := (hp.optimizer_law ha).1
  have k := (hp.optimizer_law hb).1
  rcases le_total a b with hab | hba
  · rw [tail_symm,ordered_distance h k (optimizer_mono hp ha hab),abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr hab)]
  · rw [ordered_distance k h (optimizer_mono hp hb hba),abs_of_nonneg (sub_nonneg.mpr hba)]

theorem amplitude_distance (hμ : LawAt μ a) (hν : LawAt ν b) {t : ℝ} (ht : 0 < t) :
    |amplitude μ t - amplitude ν t| ≤ t * tailDistance μ ν := by
  refine (abs_norm_sub_norm_le (charFun μ t) (charFun ν t)).trans ?_
  rw [← char_sub hμ hν, norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos ht]
  exact mul_le_mul_of_nonneg_left (hat_bound _ _) ht.le

theorem penalty_nonneg (hμ : LawAt μ a) (ha : 0 < a) (hi : FiniteCost μ) :
    0 ≤ penalty μ a := add_nonneg (sq_nonneg _) (gap_nonneg hμ ha hi)

theorem penalty_bounds (hμ : LawAt μ a) (ha : 0 < a) (hi : FiniteCost μ)
    (hd : penalty μ a ≤ d^2) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) :
    |a-1| ≤ 3*d ∧ gap μ a ≤ d^2 := by
  have hg := gap_nonneg hμ ha hi
  unfold penalty at hd
  refine ⟨?_,by linarith [sq_nonneg (√a-1)]⟩
  have hh : |√a-1| ≤ d := by
    apply le_of_sq_le_sq _ hd₀
    rw [sq_abs]
    linarith
  have hu := (abs_le.mp hh).2
  rw [show a-1 = (√a-1)*(√a+1) by nlinarith [sq_sqrt ha.le], abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ √a+1),mul_comm 3]
  exact mul_le_mul hh (by linarith) (by positivity) hd₀

theorem penalty_distance (hp : Best p) (hμ : LawAt μ a) (ha : 0 < a) (hi : FiniteCost μ)
    (hd : penalty μ a ≤ d^2) (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) :
    tailDistance μ (optimizer p 1) ≤ 10000000*d := by
  obtain ⟨he,hg⟩ := penalty_bounds hμ ha hi hd hd₀ hd₁
  rw [gap,hp.series_eq] at hg
  have hu : a ≤ 4 := by linarith [(abs_le.mp he).2]
  have hs : tailDistance μ (optimizer p a) / a ≤ 2000000*d := by
    apply le_of_sq_le_sq _ (by positivity)
    have hq := div_nonneg (show 0 ≤ tailSquare μ (optimizer p a) from squareMass_nonneg _) ha.le
    linarith only [hq,hp.stability ha hμ hi,hg,sq_nonneg d]
  rw [div_le_iff₀ ha] at hs
  have ht := tail_triangle hμ (hp.1.optimizer_law zero_lt_one).1 (hp.1.optimizer_law ha).1
  rw [tail_symm _ μ,optimizer_distance hp.1 ha zero_lt_one] at ht
  linarith only [he,hs,ht,mul_le_mul_of_nonneg_left hu hd₀,hd₀]

end Prime

end MathPapers.OneSidedSmoothing
