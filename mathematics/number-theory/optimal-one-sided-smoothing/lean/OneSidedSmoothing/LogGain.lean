module

public import OneSidedSmoothing.LogIntegrated

/-!
# Uniform one-sided control of the second logarithmic shape functional
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Prime

variable {p : ℝ → ℝ} {ν : Measure ℝ} {l L : ℝ}

def logBudget (p : ℝ → ℝ) :=
  (∫ t in Ioi 1, logPhase p t ^ 2) + 2 * (|J (law (smooth p))| + first (smooth p)) + 2

theorem logarithmic_gain (hp : Best p)
    (hn : LawAt ν (first (smooth p))) (fn : FiniteCost ν)
    (kn : IntegrableOn (logKernel ν) (Ioi 0)) (hl : 0 ≤ l) (hl' : l ≤ 1) :
    l * (K (law (smooth p)) - K ν) ≤
      1000000000000 * (J ν - J (law (smooth p))) + logBudget p * l^2 := by
  obtain ⟨u,hu⟩ := variation_exists hn hp.1.smooth_window.at_first fn hp.1.smooth_window.finite
  obtain ⟨hi,he⟩ := rebate_integral hu kn (smooth_log_integrable hp.1)
  have ih := hi.mono_set (Ioi_subset_Ioi zero_le_one)
  have il : IntegrableOn (logRebate ν (law (smooth p)) u) (Ioc 0 1) := hi.mono_set Ioc_subset_Ioi_self
  have hh := rebate_large_integral hp hu hn fn ih hl
  have hl₀ := rebate_small_integral hu hn hp.1.smooth_window.at_first il
  rw [← he,← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi il ih, mul_add]
  refine (add_le_add (mul_le_mul_of_nonneg_left hl₀ hl) hh).trans ?_
  have hw := hp.stability_base hn fn
  have hx := sub_nonneg.mpr (hp.optimal hn fn)
  have hi' := mul_le_mul_of_nonneg_right pi_lt_four.le
    (squareMass_nonneg (surv ν - surv (law (smooth p))))
  change π * tailSquare _ _ ≤ 4 * tailSquare _ _ at hi'
  have hj : l^2 * (J ν - J (law (smooth p))) ≤ J ν - J (law (smooth p)) :=
    mul_le_of_le_one_left hx (pow_le_one₀ hl hl')
  unfold logBudget
  linarith only [hw,hx,hi',hj,sq_nonneg (tailDistance ν (law (smooth p))),
    sq_nonneg (l-tailDistance ν (law (smooth p))),
    mul_le_mul_of_nonneg_left (le_abs_self (J (law (smooth p)))) (sq_nonneg l)]

def logSlack (p : ℝ → ℝ) := 2000000000000 * logBudget p

theorem weighted_shape (hp : Best p)
    (hn : LawAt ν (first (smooth p))) (fn : FiniteCost ν)
    (kn : IntegrableOn (logKernel ν) (Ioi 0)) (hL : 2000000000000 ≤ L) :
    L/2 * (J ν - J (law (smooth p))) - logSlack p/L ≤
      L * (J ν - J (law (smooth p))) + (K ν - K (law (smooth p))) := by
  have hL' : 0 < L := by linarith
  have he := logarithmic_gain hp hn fn kn
    (show (0:ℝ) ≤ 2000000000000/L by positivity) (by rwa [div_le_one hL'])
  unfold logSlack
  field_simp at he ⊢
  linarith only [he]

end Prime

end MathPapers.OneSidedSmoothing
