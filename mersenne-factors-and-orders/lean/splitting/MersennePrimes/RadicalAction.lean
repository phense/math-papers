module

public import MersennePrimes.RadicalResidue
import Mathlib.Tactic

/-! Galois action on the integral generators away from the radical exponent. -/

public section
noncomputable section
namespace MersennePrimes
open NumberField IsDedekindDomain Finset

theorem radicalPair_integral {K : Type*} [Field K] [NumberField K] {n r : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hk : radicalPair n r K) :
    ∃ z a : 𝓞 K, IsPrimitiveRoot (z : K) n ∧ z^n = 1 ∧ a^r = 2 ∧
      Algebra.adjoin ℚ ({(z:K),(a:K)} : Set K) = ⊤ := by
  obtain ⟨z,a,hz,ha,ht⟩ := hk
  have iz : IsIntegral ℤ z := IsIntegral.of_pow hn (by rw [hz.pow_eq_one]; exact isIntegral_one)
  have ia : IsIntegral ℤ a := IsIntegral.of_pow hr (by
    rw [ha,← one_add_one_eq_two]
    exact isIntegral_one.add isIntegral_one)
  exact ⟨⟨z,iz⟩,⟨a,ia⟩,hz,RingOfIntegers.ext hz.pow_eq_one,RingOfIntegers.ext ha,ht⟩

theorem radicalAction_fix {K : Type*} [Field K] [NumberField K] {q : ℕ}
    {P : Ideal (𝓞 K)} [P.IsPrime] [CharP (𝓞 K ⧸ P) q]
    {σ : Gal(K/ℚ)} {u : ℕ} (hu : 0 < u)
    (hσ : ∀ x : 𝓞 K, σ • x - x^u ∈ P) {m c : ℕ} (hm : 0 < m) (hmq : m < q)
    (hc : 0 < c) (hcq : c < q) (hd : m ∣ u-1)
    (ht : (c : 𝓞 K ⧸ P)^((u-1)/m) = 1) (x : 𝓞 K) (hx : x^m = (c:𝓞 K)) :
    σ (x:K) = x := by
  let f := Ideal.Quotient.mk P
  have h₁ : (m : 𝓞 K ⧸ P) ≠ 0 :=
    (CharP.cast_eq_zero_iff _ q m).not.mpr (Nat.not_dvd_of_pos_of_lt hm hmq)
  have h₂ : (c : 𝓞 K ⧸ P) ≠ 0 :=
    (CharP.cast_eq_zero_iff _ q c).not.mpr (Nat.not_dvd_of_pos_of_lt hc hcq)
  have h₃ : f x ≠ 0 := by
    intro he
    apply h₂
    rw [← map_natCast f c,← hx,map_pow,he,zero_pow hm.ne']
  have he : f (σ • x) = f x := by
    have hu' : x^u = (x^m)^((u-1)/m)*x := by
      rw [← pow_mul,Nat.mul_div_cancel' hd,← pow_succ,Nat.sub_add_cancel hu]
    refine (Ideal.Quotient.eq.mpr (hσ x)).trans ?_
    change f (x^u) = f x
    rw [hu',hx,map_mul,map_pow,map_natCast,ht,one_mul]
  have hp : (σ • x)^m = x^m := by
    change (MulSemiringAction.toAlgHom ℤ (𝓞 K) σ x)^m = x^m
    rw [← map_pow,hx,map_natCast]
  exact RingOfIntegers.ext_iff.mp (radicalReduction f h₁ h₃ hp he)

theorem radicalAction_one {K : Type*} [Field K] [NumberField K] {n r q : ℕ}
    (hn : 0 < n) (hr : 0 < r) (hd : r ∣ n) (hk : radicalPair n r K)
    (hq : q.Prime) (hq₂ : 2 < q) (hnq : n < q)
    {P : Ideal (𝓞 K)} [P.IsPrime] [P.LiesOver (Ideal.span {(q:ℤ)})]
    {σ : Gal(K/ℚ)} {u : ℕ} (hu : 0 < u)
    (hσ : ∀ x : 𝓞 K, σ • x - x^u ∈ P) (hu' : n ∣ u-1)
    (ht : (2:ZMod q)^((u-1)/r) = 1) : σ = 1 := by
  obtain ⟨z,a,_,hz,ha,he⟩ := radicalPair_integral hn hr hk
  let _ := radicalChar hq P
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.ext_of_adjoin_eq_top he
  intro x hx
  change σ x = x
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact radicalAction_fix hu hσ hn hnq Nat.one_pos hq.one_lt hu' (by simp) z (by simpa)
  · rw [Set.mem_singleton_iff.mp hx]
    exact radicalAction_fix hu hσ hr ((Nat.le_of_dvd hn hd).trans_lt hnq)
      (by decide : 0 < 2) hq₂ (hd.trans hu') (by
        simpa using (radicalPower_transfer (S := 𝓞 K ⧸ P) hq _).mpr ht) a (by simpa)

end MersennePrimes
