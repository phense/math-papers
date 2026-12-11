import EulerIdonealNumbers.Split
import EulerIdonealNumbers.Riesz

/-!
# An analytic exclusion independent of the finite sieve
-/

namespace MathPapers.EulerIdonealNumbers

theorem not_idoneal_of_ge_fourth_power (h : GeneralizedRiemannHypothesis)
    {n : ℕ} (hn : 34 ^ 4 ≤ n) : ¬ Idoneal n := by
  obtain ⟨p, hp, hd, hl, hs⟩ := exists_split_of_grh h hn
  have hp2 : p ≠ 2 := by rintro rfl; exact hd (by omega)
  have hc : p.Coprime (4 * n) :=
    ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).pow_right 2 |>.mul_right
      (hp.coprime_iff_not_dvd.mpr fun hpn ↦ hd (hpn.mul_left 2))
  exact fun hi ↦ hi.nonsquare hp (hp.coprime_iff_not_dvd.mp hc) hl.le hs

/-- Compatibility with the previous cutoff. -/
theorem not_idoneal_of_large (h : GeneralizedRiemannHypothesis) {n : ℕ} (hn : 10 ^ 8 ≤ n) :
    ¬ Idoneal n :=
  not_idoneal_of_ge_fourth_power h (by omega)

end MathPapers.EulerIdonealNumbers
