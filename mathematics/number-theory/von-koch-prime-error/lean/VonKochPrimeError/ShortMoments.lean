module

public import VonKochPrimeError.PrimePrimitive
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.GonekSieve

/-!
# Variation of the prime moment in intervals of square root length

Use the unconditional short interval bound from the Selberg sieve.
Bounding the number of primes by the number of integers here would
lose a logarithm. A single interval length works for every subinterval.
-/

@[expose] public section
open Real Set Filter
open scoped Topology

namespace MathPapers.VonKochPrimeError.Single
noncomputable section

lemma primes_mono {x y : ℝ} (h : x ≤ y) : ⌊x⌋₊.primesLE ⊆ ⌊y⌋₊.primesLE := by
  intro p hp
  obtain ⟨hl,hr⟩ := Nat.mem_primesLE.mp hp
  exact Nat.mem_primesLE.mpr ⟨hl.trans (Nat.floor_mono h),hr⟩

lemma moment_mono : Monotone moment := by
  intro x y h
  refine Finset.sum_le_sum_of_subset_of_nonneg (primes_mono h) fun p hp _ => ?_
  have h₁ : (1:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le
  exact mul_nonneg (sub_nonneg.mpr h₁) (log_natCast_nonneg p)

/-- One constant for every real interval from x to x+15√x. -/
theorem short_moment :
    ∃ B : ℝ, 0 < B ∧ ∀ x y : ℝ, 1 ≤ x → x ≤ y → y ≤ x+15*√x →
      moment y - moment x ≤ B * (x*√x) := by
  obtain ⟨C,hC,hc⟩ := PaperLib.ZetaDerivativeMoments.exists_card_primes_Ioc_le
  refine ⟨544*C,by positivity,fun x y hx hxy hy => ?_⟩
  let L : ℕ := ⌈16*√x⌉₊
  let S := ⌊y⌋₊.primesLE \ ⌊x⌋₊.primesLE
  have hx₀ : 0 < x := by linarith
  have hy₀ : 0 < y := hx₀.trans_le hxy
  have hs : 1 ≤ √x := by simpa using sqrt_le_sqrt hx
  have ht : √x ≤ x := (sqrt_le_left hx₀.le).mpr (by nlinarith)
  have hl : 16*√x ≤ L := Nat.le_ceil _
  have hu : (L:ℝ) ≤ 17*√x := by
    have hg : (L:ℝ) < 16*√x+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hL : 2 ≤ L := by exact_mod_cast (show (2:ℝ) ≤ L by linarith)
  have hL' : (1:ℝ) < L := by linarith
  have hlog := log_pos hL'
  have sub : S ⊆ (Finset.Ioc ⌊x⌋₊ (⌊x⌋₊+L)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hp',hn⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hp₁,hp₂⟩ := Nat.mem_primesLE.mp hp'
    have h₁ : ⌊x⌋₊ < p := by
      by_contra! h
      exact hn (Nat.mem_primesLE.mpr ⟨h,hp₂⟩)
    have h₂ : (p:ℝ) ≤ y := (Nat.le_floor_iff hy₀.le).mp hp₁
    have he : (p:ℝ) ≤ ⌊x⌋₊+(L:ℝ) := by linarith [Nat.lt_floor_add_one x]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h₁,by exact_mod_cast he⟩,hp₂⟩
  have hcard : (S.card:ℝ) ≤ C*L/log L :=
    le_trans (Nat.cast_le.mpr (Finset.card_le_card sub)) (hc _ L hL)
  have hsingle (p : ℕ) (hp : p ∈ S) :
      ((p:ℝ)-1)*log p ≤ 16*x * (2*log L) := by
    obtain ⟨hp₁,hp₂⟩ := Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1
    have h₂ : (p:ℝ) ≤ y := (Nat.le_floor_iff hy₀.le).mp hp₁
    have h₃ : (p:ℝ) ≤ (L:ℝ)^2 := by
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 16*√x) hl 2
      nlinarith [sq_sqrt hx₀.le]
    have h₄ := log_le_log (by exact_mod_cast hp₂.pos : (0:ℝ) < p) h₃
    rw [log_pow] at h₄
    push_cast at h₄
    exact mul_le_mul (by linarith) h₄ (log_natCast_nonneg _) (by positivity)
  have he := Finset.sum_sdiff (f := fun p : ℕ => ((p:ℝ)-1)*log p) (primes_mono hxy)
  have he' : moment y - moment x = ∑ p ∈ S, ((p:ℝ)-1)*log p := by
    unfold moment S
    exact sub_eq_of_eq_add he.symm
  rw [he']
  refine (Finset.sum_le_card_nsmul _ _ _ hsingle).trans ?_
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 16*x*(2*log L))).trans ?_
  calc
    _ = 32*C*x*L := by field_simp; ring
    _ ≤ 32*C*x*(17*√x) := by gcongr
    _ = _ := by ring

end
end MathPapers.VonKochPrimeError.Single
