module

public import MersennePrimes.RadicalAction
import Mathlib.Tactic

/-! The converse splitting implication from a single prime of degree one. -/

public section
noncomputable section
namespace MersennePrimes
open NumberField IsDedekindDomain Finset

theorem radicalPair_test {K : Type*} [Field K] [NumberField K] {n r q : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hd : r ∣ n) (hk : radicalPair n r K)
    (hq : q.Prime) (hq₂ : 2 < q) (hnq : n < q)
    (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (Ideal.span {(q:ℤ)})]
    (hp : Ideal.absNorm P = q) : jointTest n r q := by
  let F := 𝓞 K ⧸ P
  let _ : Field F := Ideal.Quotient.field P
  let _ : Fintype F := Fintype.ofFinite F
  let _ : CharP F q := radicalChar hq P
  let f := Ideal.Quotient.mk P
  have hc : Fintype.card F = q := by
    rw [Ideal.absNorm_apply,Submodule.cardQuot_apply] at hp
    exact (Nat.card_eq_fintype_card (α := F)).symm.trans hp
  obtain ⟨z,a,hz,hz',ha,_⟩ := radicalPair_integral hn hr hk
  have hunit (x : 𝓞 K) (hx : f x ≠ 0) : f (x^(q-1)) = 1 := by
    rw [map_pow,← hc]
    exact FiniteField.pow_card_sub_one_eq_one (f x) hx
  have h₁ : f z ≠ 0 := by
    intro he
    have hh := congrArg f hz'
    rw [map_pow,he,zero_pow hn.ne',map_one] at hh
    exact zero_ne_one hh
  have h₂ : (n:F) ≠ 0 := (CharP.cast_eq_zero_iff F q n).not.mpr
    (Nat.not_dvd_of_pos_of_lt hn hnq)
  have he : z^(q-1) = 1 := by
    refine radicalReduction f h₂ (by simp : f 1 ≠ 0) ?_ ?_
    · rw [← pow_mul,mul_comm,pow_mul,hz',one_pow,one_pow]
    · rw [hunit _ h₁,map_one]
  have hdiv := hz.dvd_of_pow_eq_one (q-1) (RingOfIntegers.ext_iff.mp he)
  have h₃ : f a ≠ 0 := by
    intro ha₀
    have h₄ : (2:F) ≠ 0 := by
      simpa using (CharP.cast_eq_zero_iff F q 2).not.mpr
        (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hq₂)
    apply h₄
    rw [← show f 2 = (2:F) by simp [← one_add_one_eq_two],← ha,map_pow,ha₀,zero_pow hr.ne']
  refine ⟨hdiv,(radicalPower_transfer (S := F) hq _).mp ?_⟩
  rw [← show f 2 = (2:F) by simp [← one_add_one_eq_two],← ha,← map_pow,← pow_mul,
    Nat.mul_div_cancel' (hd.trans hdiv)]
  exact hunit _ h₃

end MersennePrimes
