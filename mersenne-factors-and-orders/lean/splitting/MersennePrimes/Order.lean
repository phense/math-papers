module

public import MersennePrimes.Components
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic

/-! Exact restrictions at the common order, including the first fixed multiplier. -/

public section
noncomputable section
namespace MersennePrimes
open Finset

theorem divisor_iff_pow {p q : ℕ} : q ∣ mersenne p ↔ (2 : ZMod q)^p = 1 := by
  have he := congrArg (fun n : ℕ ↦ (n:ZMod q)) (succ_mersenne p)
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at he
  rw [← ZMod.natCast_eq_zero_iff, ← he, add_eq_right]

theorem divisor_iff_order {p q : ℕ} (hp : p.Prime) (hq : 1 < q) :
    q ∣ mersenne p ↔ orderOf (2 : ZMod q) = p := by
  constructor
  · intro h
    exact IsPrimitiveRoot.iff_orderOf.mp (primitive_two hp hq h)
  · intro h
    exact divisor_iff_pow.mpr (orderOf_dvd_iff_pow_eq_one.mp h.dvd)

theorem common_order_product {p : ℕ} (hp : p.Prime) (s : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime) :
    (∏ q ∈ s, q) ∣ mersenne p ↔ ∀ q ∈ s, orderOf (2 : ZMod q) = p := by
  constructor
  · exact fun h q hq ↦ (divisor_iff_order hp (hs q hq).one_lt).mp
      ((dvd_prod_of_mem id hq).trans h)
  · intro ho
    induction s using Finset.induction_on with
    | empty => simp
    | @insert q s hq ih =>
      have hq' := hs q (mem_insert_self _ _)
      have hd := (divisor_iff_order hp hq'.one_lt).mpr (ho q (mem_insert_self _ _))
      have ht := fun r hr ↦ hs r (mem_insert_of_mem (s := s) hr)
      have hd' := ih ht (fun r hr ↦ ho r (mem_insert_of_mem hr))
      have hcop : q.Coprime (∏ r ∈ s, r) := by
        apply Nat.coprime_prod_right_iff.mpr
        exact fun r hr ↦ (Nat.coprime_primes hq' (ht r hr)).mpr
          (by rintro rfl; exact hq hr)
      rw [prod_insert hq]
      exact hcop.mul_dvd_of_dvd_of_dvd hd hd'

theorem two_square_of_odd {p q : ℕ} (ho : Odd p) (h : q ∣ mersenne p) :
    IsSquare (2 : ZMod q) := by
  obtain ⟨u,hu⟩ := ho
  refine ⟨2^(u+1),?_⟩
  rw [← pow_two,← pow_mul,show (u+1)*2 = p+1 by omega,pow_succ,
    divisor_iff_pow.mp h,one_mul]

theorem divisor_residue {p q : ℕ} (ho : Odd p) (hq : q.Prime) (h : q ∣ mersenne p) :
    q%8 = 1 ∨ q%8 = 7 := by
  have : Fact q.Prime := ⟨hq⟩
  have hqo := (mersenne_odd.mpr (show p ≠ 0 by have := Nat.odd_iff.mp ho; omega)).of_dvd_nat h
  have hne : q ≠ 2 := by have := Nat.odd_iff.mp hqo; omega
  exact (ZMod.exists_sq_eq_two_iff hne).mp (two_square_of_odd ho h)

theorem residue_multiplier_iff {p k : ℕ} (ho : Odd p) :
    ((2*k*p+1)%8 = 1 ∨ (2*k*p+1)%8 = 7) ↔ (k%4 = 0 ∨ (k+p)%4 = 0) := by
  have he : ((2*k*p+1)%8 = 1 ∨ (2*k*p+1)%8 = 7) ↔
      (k*p%4 = 0 ∨ k*p%4 = 3) := by rw [mul_assoc]; omega
  rw [he,Nat.mul_mod,Nat.add_mod k p]
  have hp := Nat.odd_iff.mp ho
  have ht := Nat.mod_lt p (by decide : 0<4)
  have hk := Nat.mod_lt k (by decide : 0<4)
  generalize hv : k%4 = v at hk
  generalize hw : p%4 = w at ht
  interval_cases v <;> interval_cases w <;> first | norm_num1; done | omega

theorem multiplier_residue {p k : ℕ} (ho : Odd p) (hq : (2*k*p+1).Prime)
    (h : 2*k*p+1 ∣ mersenne p) : k%4=0 ∨ (k+p)%4=0 :=
  (residue_multiplier_iff ho).mp (divisor_residue ho hq h)

theorem multiplier_one {p : ℕ} (hp : p.Prime) (hq : (2*p+1).Prime) :
    2*p+1 ∣ mersenne p ↔ p%4 = 3 := by
  have hne : 2*p+1 ≠ 2 := by omega
  have : Fact (2*p+1).Prime := ⟨hq⟩
  constructor
  · intro h
    rcases hp.eq_two_or_odd' with rfl|ho
    · norm_num [mersenne] at h
    have := divisor_residue ho hq h
    have := Nat.odd_iff.mp ho
    omega
  · intro h3
    obtain ⟨a,ha⟩ := (ZMod.exists_sq_eq_two_iff hne).mpr (Or.inr (by omega))
    have h2 : (2 : ZMod (2*p+1)) ≠ 0 := by
      have hh := hp.one_lt
      have hu : ¬ 2*p+1 ∣ 2 := fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega
      simpa using mt (ZMod.natCast_eq_zero_iff 2 (2*p+1)).mp hu
    have ha' : a ≠ 0 := fun h ↦ h2 (by rw [ha,h,zero_mul])
    rw [divisor_iff_pow,ha,← pow_two,← pow_mul]
    simpa using ZMod.pow_card_sub_one_eq_one ha'

theorem multiplier_log {p k q s : ℕ} (hp : 0 < p) (he : q = 2*k*p+1)
    {g : ZMod q} (hg : orderOf g = q-1) (hs : g^s = 2) :
    q ∣ mersenne p ↔ 2*k ∣ s := by
  rw [divisor_iff_pow,← hs,← pow_mul,← orderOf_dvd_iff_pow_eq_one,hg,
    show q-1=2*k*p by omega, Nat.mul_dvd_mul_iff_right hp]

theorem primitive_log_exists {q : ℕ} (hq : q.Prime) (ho : Odd q) :
    ∃ (g : ZMod q) (s : ℕ), orderOf g = q-1 ∧ g^s=2 := by
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod q)ˣ)
  obtain ⟨s,hs⟩ := hg (ZMod.unitOfCoprime 2 (Nat.coprime_two_left.mpr ho))
  refine ⟨g,s,?_,?_⟩
  · rw [orderOf_units,orderOf_eq_card_of_forall_mem_powers hg,Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient,Nat.totient_prime hq]
  · have hh := congrArg (Units.val : (ZMod q)ˣ → ZMod q) hs
    simpa using hh

end MersennePrimes
