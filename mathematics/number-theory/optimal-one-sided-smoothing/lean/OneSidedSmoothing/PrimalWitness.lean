module

public import OneSidedSmoothing.PrimalTest

/-!
# Integer primal certificates for the continuous extremal problem
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


open Trial

def lowerCredit (b : ℤ) (y u w z : Vec) : ℝ :=
  (total y:ℝ)^2 * debit (correlate b u) u.length + debit (correlate b w) w.length -
    2*(total y:ℝ)^2 * debit (omitZero z) 0

theorem credit_integral (b : ℤ) (y u w z : Vec) :
    IntegrableOn (majorCredit b y u w z) (Ioc 0 π) ∧
    (∫ t in Ioc 0 π, majorCredit b y u w z t) = lowerCredit b y u w z := by
  obtain ⟨hu,heu⟩ := cosine_integral (correlate b u) u.length
  obtain ⟨hw,hew⟩ := cosine_integral (correlate b w) w.length
  obtain ⟨hz,hez⟩ := cosine_integral (omitZero z) 0
  have ha := hu.const_mul ((total y:ℝ)^2)
  have hc := hz.const_mul (2*(total y:ℝ)^2)
  have ha' : IntegrableOn (fun t ↦ (total y:ℝ)^2 * cosine (correlate b u) u.length t +
      cosine (correlate b w) w.length t) (Ioc 0 π) := ha.add hw
  refine ⟨(ha.add hw).sub hc,?_⟩
  unfold majorCredit lowerCredit
  rw [integral_sub ha' hc,integral_add ha hw,integral_const_mul,integral_const_mul,
    heu,hew,hez]

variable {b : ℤ} {l y u v w z : Vec} {a : ℝ}

theorem primal_witness (h : ∀ x ∈ l, 0 ≤ x) (hp : 0 < (total l:ℝ))
    (ht : tails l = y) (hm : 0 < (total y:ℝ))
    (hb : 2*total (tails y) - (total y:ℝ) ≤ 2*total y*a)
    (hu' : 0 < (total u:ℝ)) (he : total v = total u)
    (huv : 2*(size u * size v) < b) (hyv : 2*(size y * size v) < b)
    (hw : multiply b y v = w) (hz : multiply b u v = z)
    (hu : 2*(size u * size u) < b) (hw' : 2*(size w * size w) < b) :
    seriesValue ≤ log 4 + log a - lowerCredit b y u w z / (2*(total u:ℝ)^2 * (total y:ℝ)^2) := by
  subst y
  have hi := loss_integrable l h hp
  obtain ⟨hc,hc'⟩ := credit_integral b (tails l) u w z
  have hh := integral_mono_ae hc (hi.const_mul (2*(total u:ℝ)^2*(total (tails l):ℝ))) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact primal_pointwise ht (poly_bound l h hp t) he huv hyv hw hz hu hw')
  rw [hc',integral_const_mul] at hh
  refine (trial_upper l h hp hm hb).trans (sub_le_sub_left ?_ _)
  rw [show 2*(total u:ℝ)^2*(total (tails l):ℝ)^2 =
    (2*(total u:ℝ)^2*(total (tails l):ℝ))*total (tails l) by ring,← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm (∫ t in Ioc 0 π, massLoss (tails l) t)]))
    hm.le

theorem integer_primal {D M P Q R E : ℤ} {k : ℕ} (h : ∀ x ∈ l, 0 ≤ x)
    (hp : 0 < (total l:ℝ)) (ht : tails l = y)
    (hy : total y = M) (hM : 0 < (M:ℝ))
    (hb : 2*total (tails y) - (M:ℝ) ≤ 2*M*a)
    (htU : total u = D) (htV : total v = D) (hD : 0 < (D:ℝ)) (hR : 0 < (R:ℝ))
    (huv : 2*(size u * size v) < b) (hyv : 2*(size y * size v) < b)
    (hw : multiply b y v = w) (hz : multiply b u v = z)
    (hu : 2*(size u * size u) < b) (hw' : 2*(size w * size w) < b)
    (hp' : P ≤ approximate b R u) (hq : Q ≤ approximate b R w)
    (hk : z.length ≤ 2^k+1) (hf : size (omitZero z) ≤ E) :
    seriesValue ≤ log 4 + log a -
      ((M:ℝ)^2*(P/R) + Q/R - 2*(M:ℝ)^2*(E*(2+(k:ℝ)))) / (2*(D:ℝ)^2*(M:ℝ)^2) := by
  have hh := primal_witness h hp ht (hy.symm ▸ hM) (a := a) (by rwa [hy])
    (htU.symm ▸ hD) (htV.trans htU.symm) huv hyv hw hz hu hw'
  rw [lowerCredit,hy,htU] at hh
  have hl : (P:ℝ)/R ≤ debit (correlate b u) u.length :=
    (div_le_iff₀ hR).mpr ((by exact_mod_cast hp' : (P:ℝ) ≤ approximate b R u).trans
      (approximate_lower _ _ _))
  have hl' : (Q:ℝ)/R ≤ debit (correlate b w) w.length :=
    (div_le_iff₀ hR).mpr ((by exact_mod_cast hq : (Q:ℝ) ≤ approximate b R w).trans
      (approximate_lower _ _ _))
  have he : debit (omitZero z) 0 ≤ (E:ℝ)*(2+(k:ℝ)) :=
    (debit_size _ (Nat.zero_le (2^k)) (by simpa [omitZero_length] using hk)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hf) (by positivity))
  apply hh.trans
  gcongr

end Histogram

end MathPapers.OneSidedSmoothing
