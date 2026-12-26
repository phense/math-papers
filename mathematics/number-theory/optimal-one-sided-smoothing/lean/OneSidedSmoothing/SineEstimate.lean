module

public import OneSidedSmoothing.SineControl

/-!
# A scale-free upper bound for the cost and an integrated sine estimate
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Response

open MathPapers.OneSidedSmoothing.Prime

variable {v p : ℝ → ℝ} {a L e : ℝ} {ν : Measure ℝ}

theorem benchmark (hp : Best p) : J (law (smooth p)) ≤ 9 := by
  obtain ⟨hl,hi,hj⟩ := hp.1.optimizer_law zero_lt_one
  have := hl.1
  let η := optimizer p 1
  have hk : (∫ t in Ioc 0 1, kernel η t) ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ioc ?_
    intro t ht
    rw [kernel,ite_eq_left ht.2]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (norm_charFun_le_one _)) ht.1.le
  have hd : (∫ t in Ioi 1, kernel η t) ≤ 2 := by
    have hz : (-2:ℝ) < -1 := by norm_num
    have ht := (integrableOn_Ioi_rpow_of_lt hz zero_lt_one).const_mul 2
    have hh := hi.mono_set (Ioi_subset_Ioi zero_le_one)
    have he := setIntegral_mono_on hh ht measurableSet_Ioi (fun t h ↦ by
      have h' := zero_lt_one.trans (mem_Ioi.mp h)
      rw [kernel,ite_eq_right (mem_Ioi.mp h).not_ge,sub_zero,Real.rpow_neg h'.le,Real.rpow_two]
      refine (div_le_div_of_nonneg_right (optimizer_decay hp zero_lt_one _ h') h'.le).trans_eq ?_
      field_simp)
    rw [integral_const_mul,integral_Ioi_rpow_of_lt hz zero_lt_one] at he
    norm_num at he
    exact he
  rw [J,← Ioc_union_Ioi_eq_Ioi zero_le_one,setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi zero_le_one)),
    optimalValue,log_one] at hj
  have hm := hp.1.smooth_window.first_pos
  have hb : (first (smooth p))⁻¹ ≤ 8 :=
    (inv_le_comm₀ hm (by norm_num)).mpr (by rw [← one_div];exact hp.mean_lower)
  have he := log_le_sub_one_of_pos (inv_pos.mpr hm)
  rw [log_inv] at he
  unfold η at hk hd
  linarith only [hk,hd,hj,hb,he]

theorem sine_deficit (hp : Best p) (h : Variation ν (law (smooth p)) v)
    (hn : LawAt ν (first (smooth p))) (fn : FiniteCost ν)
    (he : 0 ≤ e) :
    e*(∫ t in Ioi 0, |(hat v t).im|) ≤
      e^2*(π*tailSquare ν (law (smooth p)) + (J ν-J (law (smooth p)))) +
        J ν + π*squareMass p + 2 := by
  have hh (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : Mode p ν 1 v t := by
    rw [Mode,h.paired_eq hp.1 ht,radius]
    simp
  have hu := h.both.hat_two.norm.integrable_sq.integrableOn (s := Ioi 0)
  have hi := (h.dual hp.1 fn).1
  have hj := (hu.add hi).const_mul (e^2)
  have hk := hp.1.hat_two.norm.integrable_sq.integrableOn (s := Ioi 0)
  have hq := ((Regularity.box_both 0 1).l1.mul_const 2).integrableOn (s := Ioi 0)
  have hx : IntegrableOn (fun t ↦ e*|(hat v t).im|) (Ioi 0) :=
    (h.fourier.im.abs.const_mul e).integrableOn
  have hb := setIntegral_mono_on hx (((hj.add fn).add hk).add hq)
    measurableSet_Ioi (fun t ht ↦ by
      simpa only [bend,one_pow,one_mul,Pi.add_apply] using
        (hh t ht).sine_control hp.1 hn ht he)
  have hy : (∫ t in Ioi 0, Regularity.box 0 1 t) = 1 := by
    rw [Regularity.box,setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr Ioc_subset_Ioi_self,setIntegral_const,smul_eq_mul,volume_real_Ioc]
    norm_num
  have hw : squareMass v = tailSquare ν (law (smooth p)) :=
    integral_congr_ae (h.rep.mono fun _ hx ↦ congrArg (· ^ 2) hx)
  rw [integral_const_mul,integral_add' ((hj.add fn).add hk) hq,integral_add' (hj.add fn) hk,
    integral_add' hj fn,integral_const_mul,integral_add' hu hi,integral_mul_const,hy,one_mul,
    h.both.hat_half,hw,hp.1.hat_half] at hb
  exact hb.trans (add_le_add_left (add_le_add_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (add_le_add_right (hp.gap h hn fn) _) (sq_nonneg e)) _) _) _)

end Response

end MathPapers.OneSidedSmoothing
