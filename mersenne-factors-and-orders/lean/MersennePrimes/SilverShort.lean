module

public import MersennePrimes.SilverGlobal
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic

/-! The only eligible nonunit divisors through the square of a prime exponent are primes. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter Function Topology
open scoped Classical

variable {n m k a b d p q r i j l N R K X L M Z e Q B v Y : ℕ} {S T P U V : Finset ℕ}
variable {c h t u s z D w A δ x y ε β : ℝ} {f g : ℕ → ℝ} {F : ℝ → ℝ}

@[expose] def silverHeight (p : ℕ) (h : ℝ) := (1+h)*log p

@[expose] def silverRead (m : ℕ) (u : ℝ) :=
  ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * max (u-log d) 0

theorem silverHeight_eq (hp : p.Prime) (h : ℝ) :
    silverHeight p h = log ((p:ℝ)^h * p) := by
  have hp₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [silverHeight,log_mul (by positivity) hp₀.ne',log_rpow hp₀]
  ring

theorem silverComposite (hp : p.Prime) (hd : d ∈ (mersenne p).divisors.erase 1)
    (hc : ¬d.Prime) : p^2 < d := by
  obtain ⟨hne,hd⟩ := mem_erase.mp hd
  have hq : d.minFac ∈ (mersenne p).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne,
      (Nat.minFac_dvd d).trans (Nat.dvd_of_mem_divisors hd),(Nat.mem_divisors.mp hd).2⟩
  have he := (cofactorIndex_eq hp hq).2.1
  exact lt_of_lt_of_le (by nlinarith : p^2 < d.minFac^2)
    (Nat.minFac_sq_le_self (Nat.pos_of_mem_divisors hd) hc)

theorem silverShort (hp : p.Prime) (hs : h ≤ 1) :
    silverFactors p h = ((mersenne p).divisors.erase 1).filter
      fun d : ℕ => log d ≤ silverHeight p h := by
  have hp₀ : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hp₁ : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  ext d
  rw [silverFactors,mem_filter,mem_filter,silverHeight_eq hp h]
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨hd,hq,hn⟩ := Nat.mem_primeFactors.mp ha
    exact ⟨mem_erase.mpr ⟨hd.ne_one,Nat.mem_divisors.mpr ⟨hq,hn⟩⟩,
      log_le_log (by exact_mod_cast hd.pos) hb⟩
  · rintro ⟨ha,hb⟩
    have hu := Nat.pos_of_mem_divisors (mem_erase.mp ha).2
    have ht := (log_le_log_iff (by exact_mod_cast hu : (0:ℝ) < d)
      (by positivity : 0 < (p:ℝ)^h*p)).mp hb
    refine ⟨?_,ht⟩
    obtain ⟨hq,hn⟩ := Nat.mem_divisors.mp (mem_erase.mp ha).2
    refine Nat.mem_primeFactors.mpr ⟨?_,hq,hn⟩
    by_contra hc
    have he := silverComposite hp ha hc
    have hf := rpow_le_rpow_of_exponent_le hp₁ hs
    rw [rpow_one] at hf
    have ht' := ht.trans (mul_le_mul_of_nonneg_right hf hp₀.le)
    exact he.not_ge (by rw [sq]; exact_mod_cast ht')

end MersennePrimes
