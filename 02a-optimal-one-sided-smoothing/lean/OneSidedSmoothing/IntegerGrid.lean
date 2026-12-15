module

public import OneSidedSmoothing.RoundingCost

/-!
# An integer simplex with an explicit error on the unrestricted minimum
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


open Trial

def allowed (a K : ℕ) (l : Vec) : Bool :=
  positive l && decide (total (tails l) = (K:ℤ)) &&
    decide (6*(a:ℤ)*(2*total (tails (tails l)) - K) ≤ (12*(a:ℤ)^2+1)*K)

variable {N a K : ℕ} {l : Vec} {c : ℕ → ℝ}

theorem allowed_iff (ha : 0 < (a:ℝ)) :
    allowed a K l = true ↔ (∀ x ∈ l, 0 ≤ x) ∧ total (tails l) = (K:ℤ) ∧
      2*total (tails (tails l)) - (K:ℝ) ≤ 2*(K:ℝ)*(a+1/(12*(a:ℝ))) := by
  have he : (2*(total (tails (tails l)):ℝ) - K ≤ 2*(K:ℝ)*(a+1/(12*(a:ℝ)))) ↔
      6*(a:ℝ)*(2*total (tails (tails l)) - K) ≤ (12*(a:ℝ)^2+1)*K := by
    rw [← mul_le_mul_iff_right₀ (show (0:ℝ) < 6*a by positivity)]
    conv_lhs => rhs; rw [show 6*(a:ℝ)*(2*K*(a+1/(12*(a:ℝ)))) = (12*(a:ℝ)^2+1)*K by
      field_simp; ring]
  rw [he]
  simp only [allowed,positive,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc]
  exact_mod_cast Iff.rfl

theorem rounding_pointwise {t : ℝ} (hc : 0 < mean N c) (hK : 0 < (K:ℝ))
    (hm : total (tails l) = (K:ℤ))
    (he : ‖symbol N (fun j ↦ K/mean N c * c j) t - poly (tails l) t‖ ≤
      (N:ℝ)^3 * ‖1-wave t 1‖) (ht : t ∈ Ioc 0 π) :
    reduction N c t / mean N c ≤ trueLoss (tails l) t + (N:ℝ)^3/K := by
  have hh : ‖1-wave t 1‖ = 2*sin (t/2) := by
    rw [chord_length ⟨by linarith [ht.1,pi_pos],ht.2⟩ ht.1.ne',abs_of_pos ht.1]
  rw [hh,symbol_scale,norm_sub_rev] at he
  have hg := (norm_sub_norm_le _ _).trans he
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos hK hc)] at hg
  rw [reduction,trueLoss,ratio,hm,Int.cast_natCast]
  rw [show (mean N c - ‖symbol N c t‖)/(2*sin (t/2))/mean N c =
    (1-‖symbol N c t‖/mean N c)/(2*sin (t/2)) by field_simp]
  rw [div_le_iff₀ (half_pos ht),add_mul,div_mul_cancel₀ _ (half_pos ht).ne']
  have hh' := div_le_div_of_nonneg_right hg hK.le
  rw [sub_div,div_mul_eq_mul_div,div_right_comm,mul_div_cancel_left₀ _ hK.ne'] at hh'
  rw [div_mul_eq_mul_div]
  linarith only [hh']

theorem rounding_integral (hc : Weights N c) (hd : 0 < mean N c) (hK : 0 < (K:ℝ))
    (hl : ∀ x ∈ l, 0 ≤ x) (hm : total (tails l) = (K:ℤ))
    (he : ∀ t, ‖symbol N (fun j ↦ K/mean N c * c j) t - poly (tails l) t‖ ≤
      (N:ℝ)^3 * ‖1-wave t 1‖) :
    (∫ t in Ioc 0 π, reduction N c t)/mean N c ≤ trueGain (tails l) + π*((N:ℝ)^3/K) := by
  have hp := total_pos hl (by rw [hm]; exact_mod_cast hK)
  have hi := trueLoss_integrable l hl (by exact_mod_cast hp) (by rw [hm]; exact_mod_cast hK)
  have hj : IntegrableOn (fun _ : ℝ ↦ (N:ℝ)^3/K) (Ioc 0 π) := integrableOn_const
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hh := integral_mono_ae (hc.reduction_integrable.div_const (mean N c)) (hi.add hj)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact rounding_pointwise hd hK hm (he t) ht)
  rw [integral_div,integral_add' hi hj,setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le
    pi_pos.le,sub_zero] at hh
  exact hh

theorem integer_approximation (ha : 0 < (a:ℝ)) (hN : 6*(a:ℝ) ≤ N) (hK : 0 < (K:ℝ)) :
    ∃ l : Vec, l.length = N ∧ allowed a K l = true ∧
      log 4 + log a - trueGain (tails l) ≤ seriesValue + π*((N:ℝ)^3/K) := by
  obtain ⟨c,⟨hc,hd,hs⟩,hj⟩ := family_upper ha hN
  let u := fun j ↦ K/mean N c * c j
  have hm : mean N u = K := by
    unfold u
    rw [mean_scale,div_mul_cancel₀ _ hd.ne']
  have hu (j : ℕ) : 0 ≤ u j := mul_nonneg (by positivity) (hc.nn _)
  have hn : 0 < N := by exact_mod_cast (show (0:ℝ) < N by linarith)
  obtain ⟨l,hlen,hl,hm',he⟩ := allocate hn hu hm
  have hp := total_pos hl (by rw [hm']; exact_mod_cast hK)
  have hv : mean N u = mean N (counts l) := by
    rw [hm,← hlen,counts_mean,hm',Int.cast_natCast]
  refine ⟨l,hlen,(allowed_iff ha).mpr ⟨hl,hm',?_⟩,?_⟩
  · have hh := second_shrinks hv (fun j hj h ↦ sub_nonneg.mp (he j hj h).1)
    rw [show second N (counts l) = 2*total (tails (tails l)) - (K:ℝ) by
      rw [← hlen,counts_second _ (by exact_mod_cast hp),hm',Int.cast_natCast]] at hh
    refine hh.trans ?_
    unfold u
    rw [second_scale]
    refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (K:ℝ)/mean N c)).trans ?_
    field_simp
    exact le_rfl
  · have he' (t : ℝ) : ‖symbol N u t - poly (tails l) t‖ ≤ (N:ℝ)^3 * ‖1-wave t 1‖ := by
      have hh := counts_error hv he t
      have hsym : symbol N (counts l) t = poly (tails l) t := by
        rw [← hlen,counts_symbol _ (by exact_mod_cast hp)]
      rwa [hsym] at hh
    have hh := rounding_integral hc hd hK hl hm' he'
    rw [hc.grid_value hd] at hj
    linarith

end Histogram

end MathPapers.OneSidedSmoothing
