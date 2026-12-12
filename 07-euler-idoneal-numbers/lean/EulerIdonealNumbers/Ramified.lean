module

public import EulerIdonealNumbers.Theta
public import TauCeti.NumberTheory.NumberField.Quadratic.TotalRamification
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Rat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# The ideals of norm d j²

Each divisor of the radical of the discriminant gives a disjoint series
inside the Gaussian sum over nonzero ideals.
-/

@[expose] public section

namespace MathPapers.EulerIdonealNumbers.Central

open Real NumberField MeasureTheory Set
open scoped nonZeroDivisors

noncomputable section

variable {K : Type} [Field K] [NumberField K] {R : ℕ}

private theorem ramified_norm (hK : Module.finrank ℚ K = 2)
    {p : ℕ} (h : p ∈ ramifiedPrimes K) : ∃ I : Ideal (𝓞 K), Ideal.absNorm I = p := by
  have hp := prime_of_mem_ramifiedPrimes h
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨I, -, hI, hIP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (Ideal.span {(p : ℤ)}) (⊥ : Ideal (𝓞 K))
    (by simp [Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))])
  have : I.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hIP.symm⟩
  exact ⟨I, absNorm_eq_of_mem_ramifiedPrimes hK h I⟩

private theorem norm_family (hK : Module.finrank ℚ K = 2)
    (hs : Squarefree R) (hr : ∀ p : ℕ, p.Prime → p ∣ R → p ∈ ramifiedPrimes K)
    (d : ↥R.divisors) (j : ℕ) :
    ∃ I : (Ideal (𝓞 K))⁰, Ideal.absNorm I.val = (j+1)^2 * d.val := by
  classical
  have hd := (Nat.mem_divisors.mp d.property).1
  have hsf := hs.squarefree_of_dvd hd
  have ex (p : ℕ) : ∃ I : Ideal (𝓞 K), p ∈ d.val.primeFactors → Ideal.absNorm I = p := by
    by_cases h : p ∈ d.val.primeFactors
    · obtain ⟨hp,hpd,_⟩ := Nat.mem_primeFactors.mp h
      obtain ⟨I,hI⟩ := ramified_norm hK (hr p hp (hpd.trans hd))
      exact ⟨I,fun _ ↦ hI⟩
    exact ⟨1,fun h' ↦ (h h').elim⟩
  choose P hP using ex
  let I := Ideal.span {((j+1 : ℕ) : 𝓞 K)} * ∏ p ∈ d.val.primeFactors, P p
  have hI : Ideal.absNorm I = (j+1)^2 * d.val := by
    unfold I
    rw [map_mul, Ideal.absNorm_span_natCast, RingOfIntegers.rank, hK, map_prod,
      Finset.prod_congr rfl hP, Nat.prod_primeFactors_of_squarefree hsf]
  exact ⟨⟨I, Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp
    (by rw [hI]; exact mul_ne_zero (by positivity) hsf.ne_zero)⟩, hI⟩

/-- Injectivity uses the squarefree part of the norm, even when j and d share primes. -/
theorem ideal_family (hK : Module.finrank ℚ K = 2)
    (hs : Squarefree R) (hr : ∀ p : ℕ, p.Prime → p ∣ R → p ∈ ramifiedPrimes K) :
    ∃ e : (↥R.divisors × ℕ) ↪ (Ideal (𝓞 K))⁰,
      ∀ d j, Ideal.absNorm (e (d,j)).val = (j+1)^2 * d.val := by
  choose f hf using norm_family hK hs hr
  have he : Function.Injective (fun x : ↥R.divisors × ℕ ↦ f x.1 x.2) := by
    rintro ⟨d,j⟩ ⟨b,k⟩ h
    change f d j = f b k at h
    have hn := (hf d j).symm.trans (h.symm ▸ hf b k : Ideal.absNorm (f d j).val = _)
    have hd := hs.squarefree_of_dvd (Nat.mem_divisors.mp d.property).1
    have hb := hs.squarefree_of_dvd (Nat.mem_divisors.mp b.property).1
    have heq : d = b := by
      apply Subtype.ext
      exact_mod_cast Rat.sq_mul_squarefree_unique (Int.squarefree_natCast.mpr hd)
        (Int.squarefree_natCast.mpr hb) (j+1) (k+1) (by positivity) (by exact_mod_cast hn)
    subst b
    have hh := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hd.ne_zero) hn
    have : j = k := by nlinarith
    rw [this]
  exact ⟨⟨_,he⟩,hf⟩

/-- The parameter b is half the logarithm of the lattice covolume. -/
def weight (b u : ℝ) (I : (Ideal (𝓞 K))⁰) : ℝ :=
  exp (-π * (Ideal.absNorm I.val : ℝ) * (u / exp b)^2)

def family (b : ℝ) (d : ℕ) (u : ℝ) := riemannPsi ((u / exp (b - log d / 2))^2)

theorem family_le_ideal_sum (hK : Module.finrank ℚ K = 2)
    (hs : Squarefree R) (hr : ∀ p : ℕ, p.Prime → p ∣ R → p ∈ ramifiedPrimes K)
    (b u : ℝ) (hg : Summable (weight (K := K) b u)) :
    ∑ d ∈ R.divisors, family b d u ≤ ∑' I : (Ideal (𝓞 K))⁰, weight b u I := by
  obtain ⟨e,he⟩ := ideal_family hK hs hr
  have h := hg.comp_injective e.injective
  refine le_trans (b := ∑' x, (weight b u ∘ e) x) ?_
    (h.tsum_le_tsum_of_inj e e.injective (fun _ _ ↦ (exp_pos _).le) (fun _ ↦ le_rfl) hg)
  rw [h.tsum_prod, ← Finset.tsum_subtype R.divisors (fun d ↦ family b d u)]
  apply le_of_eq
  apply tsum_congr
  intro d
  apply tsum_congr
  intro j
  simp only [Function.comp_apply, weight, he, Nat.cast_mul, Nat.cast_pow]
  have hd : 0 < (d.val : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors d.property
  have hx : exp (log d.val / 2)^2 = d.val := by
    rw [← exp_nat_mul, show (↑(2:ℕ) : ℝ) * (log d.val / 2) = log d.val by push_cast; ring,
      exp_log hd]
  rw [exp_sub, div_div_eq_mul_div, div_pow, mul_pow, hx]
  congr 1
  ring

theorem signs_divisors (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p) (hs : Squarefree ps.prod)
    (f : ℝ → ℝ) (t : ℝ) :
    signs f (ps.map coord) t =
      ∑ d ∈ ps.prod.divisors, f (t + coord ps.prod - log d / 2) := by
  induction ps generalizing t with
  | nil => simp [signs, coord]
  | cons p ps ih =>
    rw [List.prod_cons] at hs ⊢
    have h := hp p (by simp)
    have hs' := hs.squarefree_of_dvd (dvd_mul_left _ _)
    have ih' := ih (fun q hq ↦ hp q (by simp [hq])) hs'
    have hlog : coord (p * ps.prod) = coord p + coord ps.prod := by
      have := h.pos
      have := Nat.pos_of_ne_zero hs'.ne_zero
      simp only [coord, Nat.cast_mul, log_mul (by positivity : (p:ℝ) ≠ 0) (by positivity :
        (ps.prod:ℝ) ≠ 0), add_div]
    rw [List.map_cons, signs, ih', ih', hlog, (Nat.coprime_of_squarefree_mul hs).divisors_mul,
      Finset.sum_map]
    erw [Finset.sum_attach (f := fun x : ℕ × ℕ ↦ f (t + (coord p + coord ps.prod) -
      log (↑(x.1 * x.2) : ℝ) / 2)), Finset.sum_product, h.divisors,
      Finset.sum_insert (by simp [h.ne_one.symm]), Finset.sum_singleton]
    simp only [one_mul, add_assoc]
    congr 1
    apply Finset.sum_congr rfl
    intro d hd
    have := h.pos
    have := Nat.pos_of_mem_divisors hd
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
    unfold coord
    congr 1
    ring

/-- Ideal theta series, with the zero ideal omitted. -/
def idealSum (K : Type) [Field K] [NumberField K] (b u : ℝ) :=
  ∑' I : (Ideal (𝓞 K))⁰, weight b u I

private theorem term_upper (b : ℝ) (d : ℕ) (hd : 0 < d)
    (hi : IntervalIntegrable (family b d) volume 1 (exp (max b 0))) :
    term (b - log d / 2) ≤ 4 * (∫ u in (1:ℝ)..exp (max b 0), family b d u) - 1 := by
  let z := b - log d / 2
  have hz : z ≤ b := sub_le_self _ (div_nonneg (log_nonneg (by exact_mod_cast hd)) (by norm_num))
  have he : 1 ≤ exp (max z 0) := one_le_exp_iff.mpr (le_max_right _ _)
  have hu := exp_le_exp.mpr (max_le_max_left 0 hz)
  rw [max_comm 0 z, max_comm 0 b] at hu
  have h := intervalIntegral.integral_mono_interval le_rfl he hu
    (Filter.Eventually.of_forall fun u ↦ show 0 ≤ family b d u from
      tsum_nonneg fun _ ↦ (exp_pos _).le) hi
  have ht : (∫ u in (1:ℝ)..exp (max z 0), jacobiTheta₃ ((u / exp z)^2) - 1) =
      2 * ∫ u in (1:ℝ)..exp (max z 0), family b d u := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u hu'
    rw [uIcc_of_le he] at hu'
    have : 0 < u := zero_lt_one.trans_le hu'.1
    change jacobiTheta₃ ((u / exp z)^2) - 1 = 2 * riemannPsi ((u / exp z)^2)
    rw [riemannPsi_eq_jacobiTheta₃_sub_one_div_two (by positivity)]
    ring
  change 2 * (∫ u in (1:ℝ)..exp (max z 0), jacobiTheta₃ ((u / exp z)^2) - 1) - 1 ≤ _
  rw [ht]
  linarith only [h]

private theorem count_divisors (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p)
    (hs : Squarefree ps.prod) : (ps.prod.divisors.card : ℝ) = 2 ^ ps.length := by
  have he (xs : List ℝ) (t : ℝ) : signs (fun _ ↦ 1) xs t = 2 ^ xs.length := by
    induction xs generalizing t with
    | nil => simp [signs]
    | cons x xs ih => rw [signs,ih,ih,List.length_cons,pow_succ]; ring
  simpa [he] using (signs_divisors ps hp hs (fun _ ↦ 1) 0).symm

/-- Truncating the ramified families inside an integrable ideal theta series. -/
theorem truncated_le_integral (hK : Module.finrank ℚ K = 2)
    (ps : List ℕ) (hp : ∀ p ∈ ps, Nat.Prime p) (hs : Squarefree ps.prod)
    (hr : ∀ p : ℕ, p.Prime → p ∣ ps.prod → p ∈ ramifiedPrimes K)
    (b t : ℝ) (hb : t + coord ps.prod = b)
    (hg : ∀ u : ℝ, 1 < u → Summable (weight (K := K) b u))
    (hi : IntegrableOn (idealSum K b) (Ioi 1)) :
    signs term (ps.map coord) t ≤ 4 * (∫ u in Ioi 1, idealSum K b u) - 2 ^ ps.length := by
  let B := exp (max b 0)
  have he : 1 ≤ B := one_le_exp_iff.mpr (le_max_right _ _)
  have hc (d : ℕ) : ContinuousOn (family b d) (Icc 1 B) := by
    apply contDiffOn_riemannPsi.continuousOn.comp
      ((continuous_id.div_const (exp (b - log d / 2))).pow 2).continuousOn
    intro u hu
    have hu' := zero_lt_one.trans_le hu.1
    exact pow_pos (div_pos hu' (exp_pos _)) _
  have hf (d : ℕ) : IntervalIntegrable (family b d) volume 1 B := (hc d).intervalIntegrable_of_Icc he
  have hl : (∫ u in (1:ℝ)..B, ∑ d ∈ ps.prod.divisors, family b d u) ≤
      ∫ u in Ioi 1, idealSum K b u := by
    rw [intervalIntegral.integral_of_le he]
    refine le_trans ?_ (setIntegral_mono_set hi
      (Filter.Eventually.of_forall fun u ↦ show 0 ≤ idealSum K b u from
        tsum_nonneg fun _ ↦ (exp_pos _).le) (Filter.Eventually.of_forall
          (show Ioc 1 B ⊆ Ioi (1:ℝ) from Ioc_subset_Ioi_self)))
    refine setIntegral_mono_on ?_ (hi.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
      (fun u hu ↦ family_le_ideal_sum hK hs hr b u (hg u hu.1))
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le he).mp
      ((continuousOn_finsetSum _ fun d _ ↦ hc d).intervalIntegrable_of_Icc he)
  rw [intervalIntegral.integral_finsetSum (fun d _ ↦ hf d)] at hl
  rw [signs_divisors ps hp hs, hb]
  refine le_trans (Finset.sum_le_sum (fun d hd ↦ term_upper b d
    (Nat.pos_of_mem_divisors hd) (hf d))) ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one,
    count_divisors ps hp hs]
  exact sub_le_sub (mul_le_mul_of_nonneg_left hl (by norm_num)) le_rfl

end
end MathPapers.EulerIdonealNumbers.Central
