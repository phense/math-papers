module

public import MersennePrimes.ProgressionDyad
public import MersennePrimes.RoughPairOrder
import Mathlib.Tactic

/-! Prime supply with an odd rough quarter predecessor in the desired residue class. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

@[expose] def fivePrimes (η X : ℝ) :=
  progressionDyad 5 32 X (sevenTests (X^η))

theorem five_primes_lower :
    ∃ η c : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < c ∧ ∀ᶠ X : ℝ in atTop,
      c*(X/(log X)^2) ≤ ((fivePrimes η X).card:ℝ) := by
  obtain ⟨η,c,hη,hu,hc,h⟩ := progression_dyad_lower
  refine ⟨η,c/16,hη,hu,by positivity,?_⟩
  filter_upwards [h 5 32 (by decide) (by decide),eventually_gt_atTop 0] with X he hx
  have hh : ∀ l ∈ sevenTests (X^η),
      l.Prime ∧ 3 ≤ l ∧ (l:ℝ) ≤ X^η ∧ Nat.Coprime 32 l := by
    intro l hl
    obtain ⟨hp,h3,hx⟩ := (mem_sevenTests (by positivity : 0 ≤ X^η)).mp hl
    exact ⟨hp,h3,hx,(Nat.coprime_of_lt_prime (by decide : (2:ℕ) ≠ 0) h3 hp).symm.pow_left 5⟩
  have h' := he _ hh
  rw [show (32:ℕ).totient = 16 by decide,Nat.cast_ofNat] at h'
  unfold fivePrimes
  linarith

theorem five_quarter {η X : ℝ} (hx : 8 ≤ X) {q : ℕ} (h : q ∈ fivePrimes η X) :
    q.Prime ∧ X < q ∧ (q:ℝ) ≤ 2*X ∧ q ≡ 5 [MOD 8] ∧ q = 4*(q/4)+1 ∧
    q/4%8 = 1 ∧ Odd (q/4) ∧ 0 < q/4 ∧ ((q/4:ℕ):ℝ) < X ∧ freeThrough (X^η) (q/4) := by
  have hx0 : 0 ≤ X := by linarith
  obtain ⟨hp,hl,hu,hr,hs⟩ := (mem_progressionDyad hx0).mp h
  change q%32 = 5%32 at hr
  have he : q = 4*(q/4)+1 := by omega
  have hh : (q:ℝ) = 4*((q/4:ℕ):ℝ)+1 := by exact_mod_cast he
  refine ⟨hp,hl,hu,by change q%8 = 5%8; omega,he,by omega,Nat.odd_iff.mpr (by omega),
    by omega,by linarith,?_⟩
  intro l hl hd
  have ho : Odd l := (Nat.odd_iff.mpr (by omega : q/4%2 = 1)).of_dvd_nat hd
  have h3 : 3 ≤ l := by have := hl.two_le; have := Nat.odd_iff.mp ho; omega
  by_contra! hle
  exact hs l ((mem_sevenTests (by positivity : 0 ≤ X^η)).mpr ⟨hl,h3,hle⟩)
    (hd.trans (show q/4 ∣ q-1 from ⟨4,by omega⟩))

theorem five_quarter_inj {η X : ℝ} (hx : 8 ≤ X) {q r : ℕ}
    (hq : q ∈ fivePrimes η X) (hr : r ∈ fivePrimes η X) (he : q/4 = r/4) : q = r := by
  have hh := (five_quarter hx hq).2.2.2.2.1
  have hh' := (five_quarter hx hr).2.2.2.2.1
  omega

end MersennePrimes
