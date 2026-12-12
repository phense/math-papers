module

public import EulerIdonealNumbers.Genus
public import EulerIdonealNumbers.Ramified
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import PaperLib.NumberTheory.LSeries.DirichletEta.LandauPositivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Reduction to the central identity for the full ideal theta series

The convergence proof uses the Dedekind zeta series at 2. Neither the central
identity nor the Gaussian series refers to ambiguous classes or to a cutoff.
-/

@[expose] public section

namespace MathPapers.EulerIdonealNumbers.Central

open Real NumberField MeasureTheory Set TauCeti.Multiquadratic
open scoped nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private def majorant (I : (Ideal (𝓞 K))⁰) := (Ideal.absNorm I.val : ℝ) ^ (-(2:ℝ))

private theorem sum_majorant : Summable (majorant (K := K)) :=
  TauCeti.summable_absNorm_rpow_ideal_iff.mpr (by norm_num)

private theorem weight_bound (b u : ℝ) (hu : 0 < u) (I : (Ideal (𝓞 K))⁰) :
    weight b u I ≤ (2 * exp b ^ 4 / π^2 * u ^ (-(4:ℝ))) * majorant I := by
  let x := π * (Ideal.absNorm I.val : ℝ) * (u / exp b)^2
  have hn : 0 < (Ideal.absNorm I.val : ℝ) := by
    exact_mod_cast Ideal.absNorm_pos_of_nonZeroDivisors I
  have hx : 0 < x := by unfold x; positivity
  have hl := Real.sum_le_exp_of_nonneg hx.le 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at hl
  have hw : exp (-x) ≤ 2 / x^2 := by
    rw [exp_neg, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  rw [weight, neg_mul, neg_mul, majorant, rpow_neg hn.le, rpow_two,
    rpow_neg hu.le, show u ^ (4:ℝ) = u ^ (4:ℕ) by norm_cast]
  refine hw.trans_eq ?_
  unfold x
  field_simp

theorem summable_weight (b u : ℝ) (hu : 0 < u) : Summable (weight (K := K) b u) :=
  Summable.of_nonneg_of_le (fun _ ↦ (exp_pos _).le) (weight_bound b u hu)
    (sum_majorant.mul_left _)

theorem integrable_idealSum (K : Type) [Field K] [NumberField K] (b : ℝ) :
    IntegrableOn (idealSum K b) (Ioi 1) := by
  have : Countable (Ideal (𝓞 K))⁰ := by
    apply Set.countable_univ_iff.mp
    exact (summable_weight (K := K) b 1 zero_lt_one).countable_support.mono
      fun _ _ ↦ (exp_pos _).ne'
  have hm : Measurable (idealSum K b) := by
    unfold idealSum
    apply Measurable.tsum
    intro I
    unfold weight
    fun_prop
  have hu := integrableOn_Ioi_rpow_of_lt (by norm_num : -(4:ℝ) < -1) (zero_lt_one : (0:ℝ) < 1)
  apply ((hu.const_mul (2 * exp b ^ 4 / π^2)).mul_const
    (∑' I : (Ideal (𝓞 K))⁰, majorant I)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hp := zero_lt_one.trans (show 1 < u from hu)
  rw [Real.norm_of_nonneg (show 0 ≤ idealSum K b u from tsum_nonneg fun _ ↦ (exp_pos _).le)]
  exact ((summable_weight b u hp).tsum_le_tsum (weight_bound b u hp)
    (sum_majorant.mul_left _)).trans_eq (sum_majorant.tsum_mul_left _)

/-- Gaussian scale with exp(2b) = √q / 2. -/
def base (q : ℕ) := coord q - 2 * coord 2

abbrev Quad (q : ℕ) := QuadraticAlgebra ℚ (Int.cast (-(q : ℤ)) : ℚ) 0

def value {q : ℕ} (hD : Int.IsFundamentalDiscr (-(q : ℤ))) : ℝ :=
  letI := hD.neZero_natAbs
  ((fundamentalDiscriminantCharCast ℂ _ hD).LFunction (1/2)).re

/-- The central Mellin identity of Section 3.1, for an arbitrary fundamental
discriminant below -4. Proved in the Hecke module. -/
def IdealIdentity : Prop :=
  ∀ (q : ℕ) [NeZero q], 4 < q → ∀ hD : Int.IsFundamentalDiscr (-(q : ℤ)),
    4 * (∫ u in Ioi 1, idealSum (Quad q) (base q) u) - 2 * classCount hD =
      exp (base q) * (riemannZeta (1/2)).re * value hD

theorem ramified_comparison (H : IdealIdentity) {q : ℕ} [NeZero q] (hq : 4 < q)
    (hD : Int.IsFundamentalDiscr (-(q : ℤ))) (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p)
    (hs : Squarefree ps.prod) (hr : ps.prod ∣ q) (t : ℝ) (hb : t + coord ps.prod = base q) :
    signs term (ps.map coord) t ≤ 2 * classCount hD - 2^ps.length +
      exp (base q) * (riemannZeta (1/2)).re * value hD := by
  have hK : Module.finrank ℚ (Quad q) = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hram (p : ℕ) (h : p.Prime) (hd : p ∣ ps.prod) : p ∈ ramifiedPrimes (Quad q) := by
    rw [mem_ramifiedPrimes_iff_dvd_discr h,
      QuadraticAlgebra.discr_eq_iff_isFundamentalDiscr.mpr hD, dvd_neg, Int.natCast_dvd_natCast]
    exact hd.trans hr
  have hl := truncated_le_integral hK ps hp hs hram _ t hb
    (fun u hu ↦ summable_weight _ u (zero_lt_one.trans hu)) (integrable_idealSum _ _)
  linarith only [hl, H q hq hD]

private theorem coord_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    coord (a*b) = coord a + coord b := by
  rw [coord, Nat.cast_mul, log_mul (by positivity) (by positivity), add_div]
  rfl

private theorem base_four {m : ℕ} (hm : 0 < m) : base (4*m) = coord m := by
  rw [base, coord_mul (by decide) hm, show 4 = 2*2 by decide,
    coord_mul (by decide) (by decide)]
  ring

private theorem value_congr {D E : ℤ} (h : D = E) (hd : Int.IsFundamentalDiscr D)
    (he : Int.IsFundamentalDiscr E) :
    (letI := hd.neZero_natAbs
     ((fundamentalDiscriminantCharCast ℂ _ hd).LFunction (1/2)).re) =
    (letI := he.neZero_natAbs
     ((fundamentalDiscriminantCharCast ℂ _ he).LFunction (1/2)).re) := by
  subst E
  rfl

/-- Genus theory cancels the constant terms for an idoneal maximal order. -/
theorem comparison_of_identity (H : IdealIdentity) : Comparison := by
  intro m hm hi hD
  have : NeZero (4*m) := ⟨by omega⟩
  have heq : -((4*m : ℕ) : ℤ) = -4 * (m : ℤ) := by push_cast; ring
  have hd : Int.IsFundamentalDiscr (-((4*m : ℕ) : ℤ)) := heq.symm ▸ hD
  have hs : Squarefree m := by
    rw [show -4 * (m : ℤ) = 4 * (-(m : ℤ)) by ring, Int.isFundamentalDiscr_four_mul] at hD
    simpa using Int.squarefree_natAbs.mpr hD.1
  let r := if m % 2 = 0 then m / 2 else m
  let t := if m % 2 = 0 then 0 else -coord 2
  have hcase : Squarefree (2*r) ∧ 2*r ∣ 4*m ∧ t + coord (2*r) = base (4*m) := by
    rw [base_four hi.1]
    unfold r t
    split
    · rw [show 2*(m/2) = m by omega, zero_add]
      exact ⟨hs,dvd_mul_left _ _,rfl⟩
    · rw [coord_mul (by decide) hi.1]
      exact ⟨Nat.squarefree_mul_iff.mpr ⟨Nat.coprime_two_left.mpr
        (Nat.odd_iff.mpr (by omega)), Nat.squarefree_two, hs⟩,
        mul_dvd_mul (by decide : 2 ∣ 4) (dvd_refl _), by ring⟩
  have hr : r ≠ 0 := by unfold r; split <;> omega
  have hp (p : ℕ) (h : p ∈ 2 :: r.primeFactorsList) : p.Prime := by
    rcases List.mem_cons.mp h with rfl | hh
    · exact Nat.prime_two
    exact Nat.prime_of_mem_primeFactorsList hh
  have hh := ramified_comparison H (by omega : 4 < 4*m) hd _ hp
    (by simpa only [List.prod_cons,Nat.prod_primeFactorsList hr] using hcase.1)
    (by simpa only [List.prod_cons,Nat.prod_primeFactorsList hr] using hcase.2.1)
    t (by simpa only [List.prod_cons,Nat.prod_primeFactorsList hr] using hcase.2.2)
  have hc : value hd = centralValue hD := value_congr heq hd hD
  have hb : exp (base (4*m)) = (m:ℝ) ^ (1/4:ℝ) := by
    rw [base_four hi.1, coord, rpow_def_of_pos (by positivity)]
    congr 1
    ring
  rw [even_genus_count hd hi, Nat.cast_pow, Nat.cast_ofNat, List.length_cons,
    pow_succ, hb, hc] at hh
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    PaperLib.DirichletEta.riemannZeta_half_re_neg.le), neg_neg]
  refine hh.trans_eq ?_
  unfold r
  ring

/-- Odd and even field discriminants use the same identity and the sign at that field only. -/
theorem field_bound_of_margin (H : IdealIdentity) {q : ℕ} [NeZero q]
    (hd : Int.IsFundamentalDiscr (-(q : ℤ))) (hi : ambiguous q)
    (hz : exp (base q) * (riemannZeta (1/2)).re * value hd ≤ margin * (2 * classCount hd)) :
    (q % 2 = 1 → q ≤ 3315) ∧ (q % 4 = 0 → q ≤ 5460) ∧ (q % 8 = 0 → q ≤ 1848) := by
  rcases Int.isFundamentalDiscr_iff_squarefree.mp hd with ⟨hmod,hs⟩ | ⟨hmod,hs,hres⟩
  · refine ⟨fun ho ↦ ?_, by omega, by omega⟩
    by_contra! h
    have hsf : Squarefree q := by simpa using Int.squarefree_natAbs.mpr hs
    have hprod := Nat.prod_primeFactorsList hsf.ne_zero
    have hl := ramified_comparison H (by omega : 4 < q) hd q.primeFactorsList
      (fun _ hp ↦ Nat.prime_of_mem_primeFactorsList hp) (hprod.symm ▸ hsf)
      (by rw [hprod]) (-(2 * coord 2)) (by rw [hprod, base]; ring)
    have hlen : q.primeFactors.card = q.primeFactorsList.length :=
      List.toFinset_card_of_nodup hsf.nodup_primeFactorsList
    have hpos : 0 < q.primeFactorsList.length := by
      by_contra! hn
      simp [List.length_eq_zero_iff.mp (by omega : q.primeFactorsList.length = 0)] at hprod
      omega
    rw [genus_count hd hi, Nat.cast_pow, Nat.cast_ofNat, hlen, ← pow_succ',
      Nat.sub_add_cancel hpos, sub_self, zero_add] at hl
    rw [genus_count hd hi, Nat.cast_pow, Nat.cast_ofNat, hlen, ← pow_succ',
      Nat.sub_add_cancel hpos] at hz
    exact (odd_positive hd ho hi h).not_ge (hl.trans hz)
  · obtain ⟨m,rfl⟩ : ∃ m : ℕ, q = 4*m := ⟨q/4,by omega⟩
    have := NeZero.pos (4*m)
    have hm : Idoneal m := (idoneal_iff_ambiguous (by omega : 0 < m)).mpr hi
    have heq : -((4*m : ℕ) : ℤ) = -4 * (m : ℤ) := by push_cast; ring
    have hD : Int.IsFundamentalDiscr (-4 * (m : ℤ)) := heq ▸ hd
    by_cases h : m ≤ 462
    · omega
    have hv : value hd = centralValue hD := value_congr heq hd hD
    have hb : exp (base (4*m)) = (m:ℝ) ^ (1/4:ℝ) := by
      rw [base_four hm.1, coord, rpow_def_of_pos (by exact_mod_cast hm.1)]
      congr 1
      ring
    rw [hv, hb, even_genus_count hd hm, Nat.cast_pow, Nat.cast_ofNat] at hz
    have hle := comparison_of_identity H m (by omega) hm hD
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      PaperLib.DirichletEta.riemannZeta_half_re_neg.le), neg_neg] at hle
    have score_nonpos (r : ℕ) (t : ℝ) (hr : (if m % 2 = 0 then m / 2 else m) = r)
        (ht : (if m % 2 = 0 then 0 else -coord 2) = t) : score r.primeFactorsList t ≤ 0 := by
      have hh := hle.trans hz
      unfold truncated at hh
      simp only [hr, ht] at hh
      have hl := margin_le_theta (coord 2 :: r.primeFactorsList.map coord) t
      rw [List.length_cons, List.length_map, pow_succ'] at hl
      unfold score
      linarith only [hl,hh]
    have hsf : Squarefree m := by
      rw [show -4 * (m : ℤ) = 4 * (-(m : ℤ)) by ring, Int.isFundamentalDiscr_four_mul] at hD
      simpa using Int.squarefree_natAbs.mpr hD.1
    by_cases he : m % 2 = 0
    · have hsf' : Squarefree (m/2) := hsf.squarefree_of_dvd ⟨2, by omega⟩
      have hp := ordered_factors hsf' (by omega)
      have hprod := Nat.prod_primeFactorsList hsf'.ne_zero
      have hh : m = 2 * (m/2).primeFactorsList.prod := by rw [hprod]; omega
      have := even_bound _ hp.1 hp.2 (hh ▸ hm)
        (score_nonpos _ _ (ite_eq_left he) (ite_eq_left he))
      omega
    · have hp := ordered_factors hsf (by omega)
      have := odd_bound _ hp.1 hp.2 (score_nonpos _ _ (ite_eq_right he) (ite_eq_right he))
      rw [Nat.prod_primeFactorsList hsf.ne_zero] at this
      omega

def radical (q : ℕ) := ∏ p ∈ q.primeFactors, p

private theorem scale_le {q : ℕ} [NeZero q] (hd : Int.IsFundamentalDiscr (-(q : ℤ))) :
    base q ≤ coord (radical q) := by
  have hh : q ≤ 4 * radical q := by
    rcases Int.isFundamentalDiscr_iff_squarefree.mp hd with ⟨_,hs⟩ | ⟨hm,hs,_⟩
    · have hq : Squarefree q := by simpa using Int.squarefree_natAbs.mpr hs
      rw [radical, Nat.prod_primeFactors_of_squarefree hq]
      omega
    · have hq : Squarefree (q/4) := by
        rw [show -(q:ℤ)/4 = -((q/4:ℕ):ℤ) by omega] at hs
        simpa only [Int.natAbs_neg, Int.natAbs_natCast] using Int.squarefree_natAbs.mpr hs
      have hsub := Nat.primeFactors_mono (show q/4 ∣ q from ⟨4,by omega⟩) (NeZero.ne q)
      have hdvd : q/4 ∣ radical q := by
        exact (Nat.prod_primeFactors_of_squarefree hq) ▸
          (Finset.prod_dvd_prod_of_subset _ _ (fun n : ℕ ↦ n) hsub)
      have hr := Nat.pos_of_ne_zero (Nat.squarefree_prod_primeFactors q).ne_zero
      unfold radical at *
      have := Nat.le_of_dvd hr hdvd
      omega
  have hl := log_le_log (show (0:ℝ) < q by exact_mod_cast NeZero.pos q)
    (show (q:ℝ) ≤ ↑(4 * radical q : ℕ) by exact_mod_cast hh)
  have he := base_four (Nat.pos_of_ne_zero (Nat.squarefree_prod_primeFactors q).ne_zero)
  change base (4 * radical q) = coord (radical q) at he
  rw [← he]; unfold base coord
  linarith

/-- Class number divided by the number of genera, with the logarithms scaled by 1/4. -/
theorem principal_genus_of_identity (H : IdealIdentity) {q : ℕ} [NeZero q] (hq : 4 < q)
    (hd : Int.IsFundamentalDiscr (-(q : ℤ))) :
    gain (max (√(variance ((radical q).primeFactorsList.map coord)) -
      (coord (radical q) - base q)) 0) ≤
      (2 * classCount hd + exp (base q) * (riemannZeta (1/2)).re * value hd) /
        2^q.primeFactors.card := by
  have hs : Squarefree (radical q) := Nat.squarefree_prod_primeFactors q
  have hp := Nat.prod_primeFactorsList hs.ne_zero
  have hc := ramified_comparison H hq hd (radical q).primeFactorsList
    (fun _ h ↦ Nat.prime_of_mem_primeFactorsList h) (by rwa [hp])
    (by rw [hp]; exact Nat.prod_primeFactors_dvd q)
    (-(coord (radical q) - base q)) (by rw [hp]; ring)
  have hlen : (radical q).primeFactorsList.length = q.primeFactors.card := by
    rw [← List.toFinset_card_of_nodup hs.nodup_primeFactorsList]
    exact congrArg Finset.card (Nat.primeFactors_prod_primeFactors q)
  have h := principal_genus_bound ((radical q).primeFactorsList.map coord)
    (h := classCount hd) (Z := exp (base q) * (riemannZeta (1/2)).re * value hd)
    (sub_nonneg.mpr (scale_le hd)) (by rw [List.length_map]; exact hc)
  rwa [List.length_map, hlen] at h

end
end MathPapers.EulerIdonealNumbers.Central
