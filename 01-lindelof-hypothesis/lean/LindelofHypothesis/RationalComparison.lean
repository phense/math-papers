module

public import LindelofHypothesis.AveragedPoles
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ChebotarevProof
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.FrobAPI
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Statement
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.UnboundedGain

/-! # The arithmetic comparison over the rationals -/

@[expose] public section
open Real Set Filter Metric Finset
open scoped Topology ComplexConjugate
namespace MathPapers.LindelofHypothesis
noncomputable section

section
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open NumberField OAI.NumberTheory.Transcendence.Arith

theorem rational_splits (p : Nat.Primes) : Splits ℚ p := by
  intro v hv
  have hw : v.place.weight ≤ 1 :=
    (Finset.single_le_sum (f := fun u : FinPlace ℚ => u.place.weight)
      (fun u _ => u.place.weight_pos.le) (mem_pPlaces_iff.mpr hv)).trans
        (sum_weight_pPlaces ℚ p).le
  simp only [Place.weight,FinPlace.place_eq,Place.deg_fin,Module.finrank_self,
    Nat.cast_one,div_one] at hw
  exact le_antisymm (by exact_mod_cast hw) v.deg_pos

theorem rational_prime_weight (g : Gal(ℚ/ℚ)) : Primes.primeWeight g = primeLogWeight := by
  funext p
  rw [Subsingleton.elim g 1,Primes.primeWeight,mass_one,ite_eq_left (rational_splits p),one_mul]
  rfl

theorem rational_frob_analytic : FrobAnalytic ℚ := by
  intro g
  rw [rational_prime_weight,Module.finrank_self]
  exact ⟨zetaPrimeResidue,rational_prime_analytic⟩

theorem rational_prime_bands : Chebotarev ℚ :=
  chebotarev ℚ rational_frob_analytic

end

section
open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField IsDedekindDomain

/-- Ordinary reduction of rational integers modulo any natural number. -/
def rationalReduction (n : ℕ) : 𝓞 ℚ →+* ZMod n :=
  (Int.castRingHom (ZMod n)).comp Rat.ringOfIntegersEquiv.toRingHom

theorem rationalReduction_ker (n : ℕ) :
    RingHom.ker (rationalReduction n) = Ideal.span {(n : 𝓞 ℚ)} := by
  ext x
  rw [RingHom.mem_ker,Ideal.mem_span_singleton,← map_dvd_iff Rat.ringOfIntegersEquiv,
    map_natCast]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd (Rat.ringOfIntegersEquiv x) n

def rationalPlace {q : ℕ} (hq : q.Prime) : HeightOneSpectrum (𝓞 ℚ) where
  asIdeal := Ideal.span {(q : 𝓞 ℚ)}
  isPrime := by
    let : Fact q.Prime := ⟨hq⟩
    rw [← rationalReduction_ker]
    exact RingHom.ker_isPrime _
  ne_bot := by
    rw [Ne,Ideal.span_singleton_eq_bot]
    exact_mod_cast hq.ne_zero

theorem rational_digit_scale {q : ℕ} (hq : q.Prime) (j : ℕ) :
    exp (j * digitCost ℚ q) = (q : ℝ)^j := by
  rw [digitCost,Module.finrank_self,Nat.cast_one,div_one,exp_nat_mul,
    exp_log (by exact_mod_cast hq.pos)]

theorem rational_digit_upper {q : ℕ} (hq : q.Prime) (j : ℕ) {n : ℕ} (hn : n ≤ q^j) :
    WidthLE (n : 𝓞 ℚ) (j * digitCost ℚ q + 1) := by
  intro σ
  rw [map_natCast,Complex.norm_natCast]
  apply le_trans _ (exp_le_exp.mpr (le_add_of_nonneg_right zero_le_one))
  rw [rational_digit_scale hq]
  exact_mod_cast hn

/-- At every digit length use the usual representatives from zero to
the modulus minus one. The bound also holds at length zero. -/
def rationalDigits {q : ℕ} (hq : q.Prime) : DigitPrime ℚ where
  q := q
  prime_q := hq
  p := rationalPlace hq
  β j := ↑(q^j : ℕ)
  β_zero := by simp
  span_β j := by
    change Ideal.span {((q^j:ℕ) : 𝓞 ℚ)} = Ideal.span {(q : 𝓞 ℚ)} ^ j
    rw [Ideal.span_singleton_pow,Nat.cast_pow]
  red j := rationalReduction (q^j)
  ker_red j := by
    change RingHom.ker _ = Ideal.span {(q : 𝓞 ℚ)} ^ j
    rw [rationalReduction_ker,Ideal.span_singleton_pow,Nat.cast_pow]
  rep _ x := ↑x.val
  red_rep j x := by
    let : NeZero q := ⟨hq.ne_zero⟩
    rw [map_natCast,ZMod.natCast_zmod_val]
  C := 1
  C_pos := zero_lt_one
  width_rep' j x := by
    let : NeZero q := ⟨hq.ne_zero⟩
    exact rational_digit_upper hq j (ZMod.val_lt x).le
  width_β' j := rational_digit_upper hq j le_rfl
  β_lower' j σ := by
    rw [map_natCast,Complex.norm_natCast,Nat.cast_pow,← rational_digit_scale hq]
    exact exp_le_exp.mpr (sub_le_self _ zero_le_one)

end

section
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open NumberField

/-- Apply the upper and lower bounds from OpenAI's arithmetic tensor
geometry with the same two prices, the same base and the same size
parameter. This argument works even if the filter of scales is trivial. -/
theorem rational_no_excess (Q : DigitPrime ℚ) (hq : 1000000 ≤ Q.q) (P : ScaleParams) :
    ∀ᶠ s in Scale.large Q.q P, ¬ BandExcess s.b s.m Q.q s.H s.core 1 primeLogWeight := by
  obtain ⟨H,J,hu⟩ := arithmeticBound ℚ rational_prime_bands Q
  obtain ⟨C,hl⟩ := gainLowerBound ℚ Q hq P H J
  obtain ⟨B,hB⟩ := hu P 1 C
  filter_upwards [hB,hl (B+1)] with s hupper hlow hexcess
  have he : s.Excess (1 : Gal(ℚ/ℚ)) := by
    rwa [Scale.Excess,Module.finrank_self,rational_prime_weight]
  obtain ⟨E,iE,neE,ι,iι,n,hn,V,lows,y,hadm,hgain⟩ := hlow
  exact (not_lt_of_ge (hupper he hadm)) ((lt_add_one B).trans_le hgain)

/-- Express the conclusion in terms of the integer scale. This form
keeps the quantifier over choices of the bands inside the limit. -/
theorem rational_bands_at_scale {q : ℕ} (hp : q.Prime) (hq : 1000000 ≤ q)
    (P : ScaleParams) :
    ∀ᶠ b : ℕ in atTop, ∀ s : Scale q P, s.b = b →
      ¬ BandExcess s.b s.m q s.H s.core 1 primeLogWeight :=
  eventually_comap.mp (rational_no_excess (rationalDigits hp) hq P)

end

end
end MathPapers.LindelofHypothesis
