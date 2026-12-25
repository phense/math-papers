module

public import MersennePrimes.OneFormError
public import MersennePrimes.Order
import Mathlib.Tactic

/-! Map small prime divisors to two linear forms of slope eight times the exponent. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

@[expose] def divisorLine (p r : ℕ) (y : ℝ) :=
  Int.linearFormsPrimeFinset 1 (fun _ ↦ ((8*p:ℕ):ℤ)) (fun _ ↦ 1-2*(p:ℤ)*r) y

@[expose] def lineValue (p r i : ℕ) := ((8*p:ℕ):ℤ)*i + (1-2*(p:ℤ)*r)

theorem divisorLine_mem {p k r : ℕ} (hp : 0 < p) (hk : 0 < k) (hr : r ≤ 3)
    (hd : (k+r)%4 = 0) (hq : (2*k*p+1).Prime) {Y : ℝ}
    (hy : ((2*k*p+1:ℕ):ℝ) ≤ Y) :
    2*k*p+1 ∈ (divisorLine p r (Y/(8*p)+1)).image (fun i ↦ (lineValue p r i).toNat) := by
  let i := (k+r)/4
  have he : 4*i = k+r := by unfold i; omega
  have hv : lineValue p r i = ((2*k*p+1:ℕ):ℤ) := by
    have hh : (4:ℤ)*i = k+r := by exact_mod_cast he
    unfold lineValue
    push_cast
    linear_combination 2*(p:ℤ)*hh
  refine mem_image.mpr ⟨i,?_,by rw [hv,Int.toNat_natCast]⟩
  apply Int.mem_linearFormsPrimeFinset_iff.mpr
  refine ⟨⟨by omega,Nat.le_floor ?_⟩,fun _ ↦ ⟨_,hq,hv⟩⟩
  have he' : (4:ℝ)*i = k+r := by exact_mod_cast he
  have hr' : (r:ℝ) ≤ 3 := by exact_mod_cast hr
  push_cast at hy
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  nlinarith [congrArg (fun z : ℝ ↦ z*p) he',mul_le_mul_of_nonneg_right hr'
    (Nat.cast_nonneg p)]

@[expose] def cappedFactors (p : ℕ) (Y : ℝ) :=
  (mersenne p).primeFactors.filter fun q : ℕ ↦ (q:ℝ) ≤ Y

theorem cappedFactors_cover {p : ℕ} (hp : p.Prime) (ho : Odd p) (Y : ℝ) :
    cappedFactors p Y ⊆
      (divisorLine p 0 (Y/(8*p)+1)).image (fun i ↦ (lineValue p 0 i).toNat) ∪
      (divisorLine p (p%4) (Y/(8*p)+1)).image (fun i ↦ (lineValue p (p%4) i).toNat) := by
  intro q hq
  obtain ⟨h,hy⟩ := mem_filter.mp hq
  obtain ⟨hq,hq',_⟩ := Nat.mem_primeFactors.mp h
  obtain ⟨k,hk,rfl⟩ := odd_divisor_coefficient hp ho hq hq'
  rcases multiplier_residue ho hq hq' with hh|hh
  · exact mem_union_left _ (divisorLine_mem hp.pos hk (by decide) (by omega) hq hy)
  exact mem_union_right _ (divisorLine_mem hp.pos hk (by omega) (by omega) hq hy)

theorem cappedFactors_card {p : ℕ} (hp : p.Prime) (ho : Odd p) (Y : ℝ) :
    (cappedFactors p Y).card ≤ (divisorLine p 0 (Y/(8*p)+1)).card +
      (divisorLine p (p%4) (Y/(8*p)+1)).card :=
  (card_le_card (cappedFactors_cover hp ho Y)).trans
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))

end MersennePrimes
