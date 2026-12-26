module

public import OneSidedSmoothing.BinWeights

/-!
# Primal tests and direct integer evaluation of the odd moment sum
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter
open scoped ENNReal Topology FourierTransform ComplexConjugate

namespace MathPapers.OneSidedSmoothing

namespace Histogram


open Trial

def productSum : Vec → Vec → ℤ
  | [],_ => 0
  | _,[] => 0
  | x::l,y::k => x*y + productSum l k

variable (l k : Vec)

theorem productSum_eq :
    (productSum l k:ℝ) = dot l (fun i ↦ (entry k i:ℝ)) := by
  induction l generalizing k with
  | nil => simp [productSum,dot]
  | cons x l ih =>
    cases k with
    | nil => simp [productSum,dot,entry,dot_const]
    | cons y k => simp [productSum,dot,ih,entry]

theorem table_lower (R : ℤ) (n : ℕ) (hl : l.length ≤ 2*n+1) :
    (productSum l (table R n):ℝ) - size l*(n:ℝ) ≤ debit l n * R := by
  rw [productSum_eq,debit,← dot_mul]
  apply sub_le_comm.mp
  rw [← dot_sub]
  refine (le_abs_self _).trans (dot_bound _ _ ?_)
  intro i hi
  rw [table_entry _ (by omega),abs_sub_comm]
  exact (approx_error _ _).trans (by exact_mod_cast (show gap i n ≤ n by unfold gap; omega))

def approximate (b R : ℤ) (v : Vec) : ℤ :=
  let w := correlate b v
  productSum w (table R v.length) - size w * v.length

theorem approximate_lower (b R : ℤ) :
    (approximate b R l:ℝ) ≤ debit (correlate b l) l.length * R := by
  have he : (correlate b l).length ≤ 2*l.length+1 := by
    simp only [correlate,multiply,length_unpack,List.length_cons,List.length_reverse]
    omega
  unfold approximate
  push_cast
  exact table_lower _ _ _ he

def massLoss (v : Vec) (t : ℝ) : ℝ :=
  (total v - ‖poly v t‖)/(2*sin (t/2))

theorem reduction_scaled (h : 0 < (total l:ℝ)) :
    massLoss (tails l) = fun t ↦ total l * reduction l.length (probabilities l) t := by
  ext t
  rw [massLoss,reduction,← symbol_tails _ h,← mean_tails _ h,norm_mul,
    ← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,
    ← mul_sub,mul_div_assoc]

theorem loss_integrable (h : ∀ x ∈ l, 0 ≤ x) (hp : 0 < (total l:ℝ)) :
    IntegrableOn (massLoss (tails l)) (Ioc 0 π) := by
  rw [reduction_scaled _ hp]
  exact (probabilities_weights l h hp).reduction_integrable.const_mul _

theorem trial_upper {a : ℝ} (h : ∀ x ∈ l, 0 ≤ x) (hp : 0 < (total l:ℝ))
    (hm : 0 < (total (tails l):ℝ))
    (hb : 2*total (tails (tails l)) - (total (tails l):ℝ) ≤ 2*total (tails l)*a) :
    seriesValue ≤ log 4 + log a - (∫ t in Ioc 0 π, massLoss (tails l) t) / total (tails l) := by
  obtain ⟨p,hp'⟩ := exists_best
  let c := probabilities l
  let N := l.length
  have hc : Weights N c := probabilities_weights _ h hp
  have hm' : (total l:ℝ) * mean N c = total (tails l) := mean_tails l hp
  have hd : 0 < mean N c := pos_of_mul_pos_right (hm'.symm ▸ hm) hp.le
  have hs : second N c ≤ 2 * mean N c * a := by
    apply le_of_mul_le_mul_left _ hp
    rw [show (total l:ℝ)*second N c = _ from second_tails l hp]
    exact hb.trans (by rw [← hm']; ring_nf; exact le_rfl)
  have he := hc.law.second_lower (integrable_grid _)
  have hl := hc.law.mix_law hd (integrable_grid _)
  have hi := hc.law.mix_finite hd (integrable_grid _)
  rw [hc.second] at he hl
  have hs' : 0 < second N c := (pow_pos hd 2).trans_le he
  let u := second N c / (2 * mean N c)
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ a := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hh := (hp'.solution hu hl).1
  rw [extendedJ,ite_eq_left hi,EReal.coe_le_coe_iff,← hp'.series_eq] at hh
  have hj : seriesValue ≤ value N a c := by
    unfold value
    linarith [log_le_log hu hu']
  rw [hc.grid_value hd] at hj
  rw [reduction_scaled _ hp,integral_const_mul,← hm',mul_div_mul_left _ _ hp.ne']
  exact hj

end Histogram

end MathPapers.OneSidedSmoothing
