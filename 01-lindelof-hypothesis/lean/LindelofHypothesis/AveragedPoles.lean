module

public import LindelofHypothesis.PrimeSample
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Gaussian.Proof
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Select.Proof
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.DirichletAPI

/-! # The finite average in the Gaussian explicit formula -/

@[expose] public section
open Real Set Filter Metric Finset
open scoped Topology ComplexConjugate
namespace MathPapers.LindelofHypothesis
noncomputable section

open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

open Selection
open scoped Classical
variable {ι : Type*} [Fintype ι] (D : DilationMix ι)

theorem rational_prime_analytic : PrimeAnalytic primeLogWeight zetaPrimeResidue 1 := by
  refine ⟨⟨primeContinuation,fun _ hz => primeContinuation_analytic hz,
    fun z hz => ⟨?_,primeContinuation_hasSum hz⟩⟩,?_,fun p => (primeLogWeight_pos p).le,
    primeLogWeight_le⟩
  · have he : z ≠ 1 := fun e => by simp [e] at hz
    rw [zetaPrimeResidue_right hz.le,ite_eq_right he]
  · intro z hz
    simp [zetaPrimeResidue_right hz.ge]

theorem rational_gaussian :
    Gaussian.Explicit (fun _ : Unit => primeLogWeight) (fun _ => zetaPrimeResidue) :=
  Gaussian.explicit (d := 1) (fun _ => rational_prime_analytic)

theorem rational_residue_conj {z : ℂ} (hz : 1/2 < z.re) :
    zetaPrimeResidue (conj z) = conj (zetaPrimeResidue z) :=
  rational_prime_analytic.conj hz

/-- Finite list of poles with nonzero multiplier. -/
def retainedPoles (S : Finset ℂ) : Finset ℂ :=
  S.filter (fun z => primeMask D z ≠ 0)

def poleSignal (S : Finset ℂ) (C : ℂ → ℂ) (c T u : ℝ) : ℝ :=
  ∑ z ∈ S, (C z * Complex.exp (phase c T u z)).re

theorem phase_shift (c T u d : ℝ) (z : ℂ) :
    phase c T (u+d) z = -(z-1)*d + phase c T u z := by
  unfold phase
  push_cast
  ring

theorem average_one_pole (z A : ℂ) (c T u : ℝ) :
    ∑ j, D.weight j * (A * Complex.exp (phase c T (u+D.shift j) z)).re =
      (A * primeMask D z * Complex.exp (phase c T u z)).re := by
  rw [primeMask,Finset.mul_sum,Finset.sum_mul,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [phase_shift,Complex.exp_add,mul_comm (D.weight j),← Complex.re_mul_ofReal]
  congr 1
  ring

theorem poleSignal_average (S : Finset ℂ) (C : ℂ → ℂ) (c T u : ℝ) :
    ∑ j, D.weight j * poleSignal S C c T (u+D.shift j) =
      poleSignal (retainedPoles D S) (fun z => C z * primeMask D z) c T u := by
  unfold poleSignal
  simp_rw [mul_sum]
  rw [sum_comm]
  simp_rw [average_one_pole]
  symm
  apply sum_subset (filter_subset _ _)
  intro z hz hn
  have he : primeMask D z = 0 := by
    by_contra he
    exact hn (mem_filter.mpr ⟨hz,he⟩)
  simp [he]

/-- The probability normalization preserves the constant term and
the error. A larger cutoff on the prime side covers every component. -/
theorem averaged_gaussian_bound {W : ℝ → ℝ} (hW : ∀ x, 0 ≤ W x)
    {S : Finset ℂ} {C : ℂ → ℂ} {c T u R L main err : ℝ}
    (hd : ∀ j, |D.shift j| + R ≤ L)
    (hb : ∀ j, main + poleSignal S C c T (u+D.shift j) - err ≤
      primeSample W T (u+D.shift j) R) :
    main + poleSignal (retainedPoles D S) (fun z => C z * primeMask D z) c T u - err ≤
      primeSample (mixWindow D W) T u L := by
  apply le_trans _ (primeSample_average D hW hd)
  have he := sum_le_sum (s := Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (hb j) (D.nonneg j))
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,D.total,one_mul,
    poleSignal_average] at he
  exact he

end
end MathPapers.LindelofHypothesis
