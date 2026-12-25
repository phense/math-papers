module

public import MersennePrimes.ShiftSelberg
import Mathlib.Tactic

/-! Keep a free Selberg level for a single linear form of arbitrary positive slope. -/

public section
noncomputable section
namespace MersennePrimes
open Real Finset Filter

theorem oneForm_remainder {q : ℕ} (a : ℤ) {P z : ℕ} (hP : Squarefree P) (hc : P.Coprime q) :
    (∑ d ∈ P.divisors.filter (fun d ↦ d ≤ z), ∑ e ∈ P.divisors.filter (fun e ↦ e ≤ z),
      (Int.linearFormSolutionCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) (d.lcm e):ℝ)) ≤ (z:ℝ)^2 := by
  let S := P.divisors.filter (fun d ↦ d ≤ z)
  have hs : S ⊆ Icc 1 z := fun _ h ↦
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have hh : (S.card:ℝ) ≤ z := Nat.cast_le.mpr ((card_le_card hs).trans (by simp))
  calc
    _ ≤ ∑ _ ∈ S, ∑ _ ∈ S, (1:ℝ) := by
      refine sum_le_sum fun d hd ↦ sum_le_sum fun e he ↦ ?_
      have hl := Nat.lcm_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)
        (Nat.dvd_of_mem_divisors (mem_filter.mp he).1)
      have hd' := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP.ne_zero hl)
      rw [Int.linearFormSolutionCount_one_eq_one_of_coprime hd' (hc.coprime_dvd_left hl) a,
        Nat.cast_one]
    _ = (S.card:ℝ)^2 := by simp [sq]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hh _

theorem oneForm_level {q : ℕ} (hq : 1 ≤ q) (a : ℤ) {y : ℝ} (hy : 0 ≤ y)
    {z : ℕ} (hz : 1 ≤ z) :
    (Int.linearFormsPrimeCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) y:ℝ) ≤
      ((q:ℝ)/q.totient)*(y/log ((z:ℝ)+1)) + ((z:ℝ)+z^2) := by
  let T := (Icc 1 z).filter fun p : ℕ ↦ p.Prime ∧ ¬ p ∣ q
  let P := ∏ p ∈ T, p
  have hP : Squarefree P := Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp r hr hne ↦ Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
      (mem_filter.mp hp).2.1 (mem_filter.mp hr).2.1).mpr hne))
    fun _ hp ↦ (mem_filter.mp hp).2.1.squarefree
  have hc : P.Coprime q := Nat.Coprime.prod_left fun _ h ↦
    (mem_filter.mp h).2.1.coprime_iff_not_dvd.mpr (mem_filter.mp h).2.2
  have ht (p : ℕ) (hp : p.Prime) (hd : p ∣ P) : p ∈ T := by
    obtain ⟨r,hr,hpr⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
    exact (Nat.prime_dvd_prime_iff_eq hp (mem_filter.mp hr).2.1 |>.mp hpr).symm ▸ hr
  have hh (p : ℕ) (hp : p.Prime) (hd : p ∣ P) :=
    Int.linearFormSolutionCount_one_eq_one_of_coprime hp.one_le (hc.coprime_dvd_left hd) a
  have hlo (p : ℕ) (hp : p.Prime) (hd : p ∣ P) :
      0 < Int.linearFormSolutionCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) p := by
    rw [hh p hp hd]; exact one_pos
  have hhi (p : ℕ) (hp : p.Prime) (hd : p ∣ P) :
      Int.linearFormSolutionCount 1 (fun _ ↦ ↑q) (fun _ ↦ a) p < p := by
    rw [hh p hp hd]; exact hp.one_lt
  let s := Int.linearFormsBoundingSieve 1 (fun _ ↦ ↑q) (fun _ ↦ a) y P hP hlo hhi
  have hr := translatedForms_upper (g := 1) (fun _ ↦ ↑q) (fun _ ↦ a) 0
    (fun _ ↦ by exact_mod_cast Nat.ne_of_gt hq) hy hP hlo hhi hz
    (fun p hp hd ↦ (mem_Icc.mp (mem_filter.mp (ht p hp hd)).1).2)
  have hzero : translatedForms (g := 1) (fun _ ↦ (q : ℤ)) (fun _ ↦ a) 0 = fun _ ↦ a := by
    funext j
    simp [translatedForms]
  rw [hzero,Nat.cast_one,one_mul] at hr
  have hu := Int.log_add_one_le_div_totient_mul_selbergSum hq a y hP hc hlo hhi
    (z := z) (fun p hp hpz hn ↦ dvd_prod_of_mem id
      (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le,hpz⟩,hp,hn⟩))
  have hs := zero_lt_one.trans_le (s.one_le_selbergSum hz)
  have hz1 : (1:ℝ) ≤ z := by exact_mod_cast hz
  have hlog := log_pos (show (1:ℝ)<z+1 by linarith)
  have hm : y/s.selbergSum z ≤ ((q:ℝ)/q.totient)*(y/log ((z:ℝ)+1)) := by
    rw [div_le_iff₀ hs,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hlog]
    exact (mul_le_mul_of_nonneg_left hu hy).trans_eq (by ring)
  refine hr.trans ?_
  have hd := oneForm_remainder (z := z) a hP hc
  exact (add_le_add_right (add_le_add hm hd) (z:ℝ)).trans_eq (by ring)

end MersennePrimes
