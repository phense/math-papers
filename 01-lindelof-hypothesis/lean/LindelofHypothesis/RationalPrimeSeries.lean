module

public import LindelofHypothesis.ZetaPrimeResidue
public import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Data.Nat.Factorization.PrimePow

/-! # The weighted prime series and its analytic correction -/

@[expose] public section
open Real Set Filter Metric Finset
open scoped Topology ComplexConjugate
namespace MathPapers.LindelofHypothesis
noncomputable section

section
open ArithmeticFunction

/-- Subtract this series from that of the von Mangoldt function. -/
def primeCorrection (n : ℕ) : ℂ :=
  if n.Prime then (vonMangoldt n : ℂ) / n else (vonMangoldt n : ℂ)

theorem weighted_prime_summable {u : ℝ} (hu : 1 < u) :
    Summable (fun p : Nat.Primes => Real.log p.val / (p.val : ℝ)^u) := by
  have ha := LSeriesSummable_vonMangoldt (s := (u : ℂ)) hu
  unfold LSeriesSummable at ha
  refine (ha.norm.subtype Nat.Prime).congr fun p => ?_
  simp only [Function.comp_apply,LSeries.norm_term_eq,Complex.ofReal_re,
    ite_eq_right p.prop.ne_zero,vonMangoldt_apply_prime p.prop,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.log_natCast_nonneg _)]

theorem prime_tail_geometric {u : ℝ} (hu : 0 < u) :
    Summable (fun k : ℕ => ((2:ℝ)^u)⁻¹ ^ (k-1)) := by
  rw [← summable_nat_add_iff 1]
  simp only [Nat.add_sub_cancel]
  exact summable_geometric_of_lt_one (by positivity)
    ((inv_lt_one₀ (by positivity)).mpr (Real.one_lt_rpow (by norm_num) hu))

/-- The extra factor 1/p for the first power yields the same summable
majorant as the second power. Subsequent powers decay geometrically. -/
theorem primeCorrection_bound (p : Nat.Primes) (k : ℕ) {u x : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1) (hx : u ≤ x) :
    ‖LSeries.term primeCorrection x (p.val ^ (k+1))‖ ≤
      Real.log p.val / (p.val : ℝ)^(2*u) * ((2:ℝ)^u)⁻¹ ^ (k-1) := by
  have hp : (2:ℝ) ≤ p.val := by exact_mod_cast p.prop.two_le
  have hp' : 1 ≤ (p.val : ℝ) := by linarith
  have hp₀ : 0 < (p.val : ℝ) := by linarith
  have hl := Real.log_natCast_nonneg p.val
  rw [LSeries.norm_term_eq,ite_eq_right (pow_ne_zero _ p.prop.ne_zero),Complex.ofReal_re]
  cases k with
  | zero =>
    simp only [zero_add,pow_one,primeCorrection,p.prop,ite_true,norm_div,Complex.norm_natCast,
      vonMangoldt_apply_prime p.prop,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl,
      Nat.zero_sub,pow_zero,mul_one]
    rw [div_div,show (p.val:ℝ)*(p.val:ℝ)^x = (p.val:ℝ)^(1+x) by
      rw [Real.rpow_add hp₀,Real.rpow_one]]
    exact div_le_div_of_nonneg_left hl (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hp' (by linarith))
  | succ k =>
    have hn : ¬(p.val ^ (k+1+1)).Prime := Nat.Prime.not_prime_pow (by omega)
    simp only [primeCorrection,ite_eq_right hn,vonMangoldt_apply_pow (Nat.succ_ne_zero (k+1)),
      vonMangoldt_apply_prime p.prop,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl,
      Nat.cast_pow,Nat.add_sub_cancel]
    rw [← Real.rpow_natCast_mul hp₀.le,inv_pow,← div_eq_mul_inv,div_div]
    refine div_le_div_of_nonneg_left hl (by positivity) ?_
    calc
      _ ≤ (p.val:ℝ)^(2*u) * ((p.val:ℝ)^u)^k := by
        gcongr
      _ = (p.val:ℝ)^((2+(k:ℝ))*u) := by
        rw [← Real.rpow_mul_natCast hp₀.le,← Real.rpow_add hp₀]
        ring_nf
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le hp'
        push_cast
        rw [show (k:ℝ)+1+1 = 2+k by ring]
        gcongr

theorem primeCorrection_summable {x : ℝ} (hx : 1/2 < x) :
    LSeriesSummable primeCorrection (x:ℂ) := by
  let u := min x 1
  have hu : 1/2 < u := lt_min hx (by norm_num)
  have hu₀ : 0 < u := by linarith
  have hm := (weighted_prime_summable (show 1 < 2*u by linarith)).mul_of_nonneg
    (prime_tail_geometric hu₀)
    (fun p => div_nonneg (Real.log_natCast_nonneg _) (by positivity))
    (fun k => by dsimp; positivity)
  rw [LSeriesSummable,← summable_norm_iff]
  let F (n : ℕ) := ‖LSeries.term primeCorrection x n‖
  have he : {n | IsPrimePow n}.indicator F = F := by
    funext n
    apply Set.indicator_apply_eq_self.mpr
    intro hn
    have h₀ := vonMangoldt_eq_zero_iff.mpr hn
    simp [F,LSeries.norm_term_eq,primeCorrection,h₀]
  change Summable F
  rw [← he,← summable_subtype_iff_indicator]
  refine (Nat.Primes.prodNatEquiv.summable_iff (f := F ∘ Subtype.val)).mp ?_
  apply hm.of_nonneg_of_le (fun _ => norm_nonneg _)
  rintro ⟨p,k⟩
  simp only [Nat.Primes.coe_prodNatEquiv_apply]
  exact primeCorrection_bound p k hu₀ (min_le_right ..) (min_le_left ..)

theorem primeCorrection_analytic {z : ℂ} (hz : 1/2 < z.re) :
    AnalyticAt ℂ (LSeries primeCorrection) z := by
  apply LSeries_analyticOnNhd
  exact lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    (fun _ hx => primeCorrection_summable hx)) (EReal.coe_lt_coe_iff.mpr hz)

end

section
open ArithmeticFunction

/-- The factor 1-1/p is kept in the prime measure. -/
def primeLogWeight (p : Nat.Primes) : ℝ :=
  ((p.val:ℝ)-1)/(p.val:ℝ)^2 * Real.log p.val

theorem primeLogWeight_pos (p : Nat.Primes) : 0 < primeLogWeight p := by
  have hp : (1:ℝ) < p.val := by exact_mod_cast p.prop.one_lt
  exact mul_pos (div_pos (sub_pos.mpr hp) (by positivity)) (Real.log_pos hp)

theorem primeLogWeight_le (p : Nat.Primes) :
    primeLogWeight p ≤ Real.log p.val / p.val := by
  have hp : (0:ℝ) < p.val := by exact_mod_cast p.prop.pos
  have hl := Real.log_natCast_nonneg p.val
  unfold primeLogWeight
  field_simp
  nlinarith

def primeContinuation (z : ℂ) : ℂ := zetaPrimePrincipal z - LSeries primeCorrection z

theorem primeContinuation_analytic {z : ℂ} (hz : 1/2 < z.re) :
    AnalyticAt ℂ (fun w => primeContinuation w - zetaPrimeResidue z / (w-z)) z := by
  apply ((zetaPrimePrincipal_analytic z).fun_sub (primeCorrection_analytic hz)).congr
  filter_upwards with w
  exact sub_right_comm ..

theorem primeLogWeight_term (z : ℂ) (p : Nat.Primes) :
    LSeries.term (fun n => (vonMangoldt n : ℂ)) z p.val - LSeries.term primeCorrection z p.val =
    (primeLogWeight p : ℂ) * Complex.exp ((1 - z) * (Real.log p.val : ℂ)) := by
  have hp : (p.val : ℂ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  have he : Complex.exp ((1 - z) * (Real.log p.val : ℂ)) = p.val / (p.val : ℂ)^z := by
    rw [Complex.natCast_log,Complex.cpow_def_of_ne_zero hp,sub_mul,one_mul,mul_comm z,
      Complex.exp_sub, Complex.exp_log hp]
  rw [he]
  simp only [LSeries.term_def,ite_eq_right p.prop.ne_zero,primeCorrection,p.prop,ite_true,
    vonMangoldt_apply_prime p.prop,primeLogWeight,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_one]
  field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hp)]

theorem primeContinuation_hasSum {z : ℂ} (hz : 1 < z.re) :
    HasSum (fun p : Nat.Primes =>
      (primeLogWeight p : ℂ) * Complex.exp ((1 - z) * (Real.log p.val : ℂ)))
      (primeContinuation z) := by
  let F := fun n => (vonMangoldt n : ℂ)
  have hc : LSeriesSummable primeCorrection z := LSeriesSummable.of_re_le_re
    (s := (z.re:ℂ)) le_rfl (primeCorrection_summable (by linarith))
  have hs : LSeriesSummable F z := LSeriesSummable_vonMangoldt hz
  have ho : HasSum (fun n => LSeries.term F z n - LSeries.term primeCorrection z n)
      (primeContinuation z) := by
    rw [primeContinuation,zetaPrimePrincipal_eq hz,← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz]
    exact (Summable.hasSum hs).sub (Summable.hasSum hc)
  have he := (Nat.Primes.coe_nat_injective.hasSum_iff (f := fun n =>
    LSeries.term F z n - LSeries.term primeCorrection z n) (by
      intro n hn
      have hnp : ¬n.Prime := fun hp => hn ⟨⟨n,hp⟩,rfl⟩
      simp [F,LSeries.term_def,primeCorrection,hnp])).mpr ho
  exact he.congr_fun (fun p => (primeLogWeight_term z p).symm)

end

end
end MathPapers.LindelofHypothesis
