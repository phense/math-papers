module

public import VonKochPrimeError.SingleFinite
public import VonKochPrimeError.PrimePrimitive

/-!
# Three evaluations of a single prime window

On every interval [N,N+1], the window is exactly quadratic in 1/x
when the dilation is integral. Endpoint primes have coefficient zero.
A difference at the two ends and their harmonic mean therefore extracts
the difference of two weighted prime sums without any remainder.
-/

@[expose] public section
open Real Set Filter Chebyshev
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

def harmonic (u v : ℝ) : ℝ := 2*u*v/(u+v)

/-- Reciprocal second difference on a unit interval. -/
def curvature (q u : ℝ) : ℝ :=
  2 * (u*(u+1))^2 *
    (primeSum q u - 2*primeSum q (harmonic u (u+1)) + primeSum q (u+1))

private def polynomial (b x y : ℝ) : ℝ :=
  ∑ p ∈ ⌊x⌋₊.primesLE, weight p * (1-(p:ℝ)*b/y)^2

private lemma cell {x y : ℝ} (hx : 1 ≤ x) (h₁ : (⌊x⌋₊:ℝ) ≤ y)
    (h₂ : y ≤ (⌊x⌋₊:ℝ)+1) {b : ℕ} (hb : 0 < b) :
    accumulate ramp (log (y/b)) = polynomial b (x/b) y := by
  have hx₀ : 0 < x := by linarith
  have hn : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (Nat.le_floor (show ((1:ℕ):ℝ) ≤ x by simpa using hx))
  have hy : 0 < y := by linarith
  have hb₀ : (0:ℝ) < b := by exact_mod_cast hb
  have hu (p : ℕ) : (p:ℝ) ≤ x/b ↔ p*b ≤ ⌊x⌋₊ := by
    rw [le_div_iff₀ hb₀,Nat.le_floor_iff hx₀.le,Nat.cast_mul]
  have hs : ⌊x/b⌋₊.primesLE ⊆ ⌊y/b⌋₊.primesLE := by
    intro p hp
    obtain ⟨hl,hr⟩ := Nat.mem_primesLE.mp hp
    have hm := (hu p).mp ((Nat.le_floor_iff (by positivity)).mp hl)
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor ((le_div_iff₀ hb₀).mpr
      (le_trans (by exact_mod_cast hm) h₁)),hr⟩
  rw [accumulate_eq (fun _ => ramp_zero) (le_refl _),exp_log (by positivity)]
  have he (p : ℕ) (hp : p ∈ ⌊y/b⌋₊.primesLE) :
      ramp (log (y/b)-log p) = (1-(p:ℝ)*b/y)^2 := by
    obtain ⟨hl,hr⟩ := Nat.mem_primesLE.mp hp
    have hp₀ : (0:ℝ) < p := by exact_mod_cast hr.pos
    have hu' : (p:ℝ) ≤ y/b := (Nat.le_floor_iff (by positivity)).mp hl
    have hv : (p:ℝ)*b/y ≤ 1 := (div_le_one hy).mpr ((le_div_iff₀ hb₀).mp hu')
    rw [ramp,neg_sub,exp_sub,exp_log hp₀,exp_log (by positivity),div_div_eq_mul_div,
      max_eq_right (sub_nonneg.mpr hv)]
  rw [Finset.sum_congr rfl (fun p hp => congrArg (weight p * ·) (he p hp))]
  unfold polynomial
  symm
  refine Finset.sum_subset hs ?_
  intro p hp hn'
  obtain ⟨hl,hr⟩ := Nat.mem_primesLE.mp hp
  have hu' : (p:ℝ) ≤ y/b := (Nat.le_floor_iff (by positivity)).mp hl
  have hlt : ⌊x⌋₊ < p*b := by
    by_contra! h
    exact hn' (Nat.mem_primesLE.mpr ⟨Nat.le_floor ((hu p).mpr h),hr⟩)
  have hh : (⌊x⌋₊:ℝ)+1 ≤ (p:ℝ)*b := by exact_mod_cast hlt
  have hy' := le_antisymm ((le_div_iff₀ hb₀).mp hu') (h₂.trans hh)
  rw [hy',div_self hy.ne',sub_self]
  ring

private lemma piece {x y : ℝ} (hx : 1 ≤ x) (h₁ : (⌊x⌋₊:ℝ) ≤ y)
    (h₂ : y ≤ (⌊x⌋₊:ℝ)+1) {q : ℕ} (hq : 1 < q) :
    primeSum q y = polynomial 1 x y - polynomial q (x/q) y := by
  have hn : (1:ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (Nat.le_floor (show ((1:ℕ):ℝ) ≤ x by simpa using hx))
  have hy : 0 < y := by linarith
  have he := cell hx h₁ h₂ (by decide : 0 < 1)
  simp only [Nat.cast_one,div_one] at he
  rw [← sample_log (by exact_mod_cast hq) hy,sample,he,← log_div hy.ne'
    (by exact_mod_cast (show q ≠ 0 by omega)),cell hx h₁ h₂ (by omega : 0 < q)]

private lemma quadratic_identity (p b : ℝ) {u : ℝ} (hu : 0 < u) :
    2 * (u*(u+1))^2 *
      ((1-p*b/u)^2 - 2*(1-p*b/harmonic u (u+1))^2 + (1-p*b/(u+1))^2) = b^2 * p^2 := by
  unfold harmonic
  field_simp
  ring

private lemma polynomial_identity (b x : ℝ) {u : ℝ} (hu : 0 < u) :
    2 * (u*(u+1))^2 * (polynomial b x u - 2*polynomial b x (harmonic u (u+1)) +
      polynomial b x (u+1)) = b^2 * moment x := by
  unfold polynomial moment
  rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp₀ : (0:ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
  have he : weight p * (p:ℝ)^2 = ((p:ℝ)-1) * log p := by
    unfold weight
    field_simp
  rw [← he]
  linear_combination weight p * quadratic_identity p b hu

/-- Primes at either endpoint are allowed. The two endpoints of
the interval may themselves be primes or integer multiples of primes. -/
theorem curvature_eq {q : ℕ} (hq : 1 < q) {x : ℝ} (hx : 1 ≤ x) :
    curvature q ⌊x⌋₊ = moment x - (q:ℝ)^2 * moment (x/q) := by
  have hn : (1:ℝ) ≤ ⌊x⌋₊ := by
    exact_mod_cast Nat.le_floor (show ((1:ℕ):ℝ) ≤ x by simpa using hx)
  let u : ℝ := ⌊x⌋₊
  have hu : 0 < u := by unfold u; linarith
  have hh : u ≤ harmonic u (u+1) := by
    rw [harmonic,le_div_iff₀ (by positivity)]
    nlinarith
  have hh' : harmonic u (u+1) ≤ u+1 := by
    rw [harmonic,div_le_iff₀ (by positivity)]
    nlinarith
  have hu' : u ≤ u+1 := by linarith
  change curvature q u = _
  rw [curvature,piece hx (le_refl u) hu' hq,piece hx hh hh' hq,piece hx hu' le_rfl hq]
  have h₁ := polynomial_identity 1 x hu
  rw [one_pow,one_mul] at h₁
  linear_combination h₁ - polynomial_identity q (x/q) hu

end
end MathPapers.VonKochPrimeError.Single
