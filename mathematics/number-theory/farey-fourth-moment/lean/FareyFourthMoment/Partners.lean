-- SPDX-License-Identifier: CC-BY-4.0
module

public import FareyFourthMoment.Rectangle
import Mathlib.Tactic

/-!
# Pairing opposite sides at one center

An endpoint has only the inward side. Repeating that side makes the
pairing a permutation without identifying the two endpoint tests.
-/

@[expose] public section
noncomputable section
namespace FareyFourthMoment
open Set

def mate (i : Index) : Index :=
  if i.2.1 = 0 then i else ⟨i.1,i.1-i.2.1,!i.2.2⟩

theorem mate_denom (i : Index) : (mate i).1 = i.1 := by unfold mate; split <;> rfl

theorem mate_center {i : Index} (h : i.2.1 < i.1) : center (mate i) = center i := by
  rcases i with ⟨q,a,u⟩
  change a < q at h
  by_cases ha : a = 0
  · simp [mate,ha]
  cases u <;> simp [mate,center,num,ha,Nat.sub_sub_self h.le]

def orient (n : ℕ) (i : Index) (t : ℝ) :=
  if i.2.2 then -U n (point n i t) else U n (point n i t)

def offset (n : ℕ) (i : Index) := U n ((i.2.1 : ℝ)/i.1)
def baseHeight (n : ℕ) (i : Index) (t : ℝ) := U n (t/n) / i.1

theorem orient_sq (n : ℕ) (i : Index) (t : ℝ) :
    orient n i t ^ 2 = U n (point n i t) ^ 2 := by
  unfold orient
  split <;> ring

theorem orient_fourth (n : ℕ) (i : Index) (t : ℝ) :
    orient n i t ^ 4 = U n (point n i t) ^ 4 := by
  unfold orient
  split <;> ring

variable {n : ℕ} {Q L t : ℝ} {i : Index}

theorem RangeBound.partner (w : RangeBound n Q L) (hi : i ∈ windowsAt Q) :
    mate i ∈ windowsAt Q ∧ mate (mate i) = i := by
  rcases i with ⟨q,a,u⟩
  obtain ⟨hq,hb,ha,hc⟩ := w.den.mem_windows.mp hi
  change a < q at ha
  change a.Coprime q at hc
  by_cases h : a = 0
  · simpa [mate,h] using hi
  have he : q-a ≠ 0 := by omega
  constructor
  · rw [w.den.mem_windows]
    simp only [mate, h, ↓reduceIte]
    exact ⟨hq,hb,by omega,(Nat.coprime_self_sub_left ha.le).mpr hc⟩
  · simp [mate,h,he,Nat.sub_sub_self ha.le]

theorem RangeBound.sum_mates (w : RangeBound n Q L) (f : Index → ℝ) :
    (∑ i ∈ windowsAt Q, f (mate i)) = ∑ i ∈ windowsAt Q, f i := by
  exact Finset.sum_bij' (fun i _ ↦ mate i) (fun i _ ↦ mate i)
    (fun _ hi ↦ (w.partner hi).1) (fun _ hi ↦ (w.partner hi).1)
    (fun _ hi ↦ (w.partner hi).2) (fun _ hi ↦ (w.partner hi).2) (fun _ _ ↦ rfl)

theorem RangeBound.offsets (w : RangeBound n Q L) (hi : i ∈ windowsAt Q) :
    |offset n (mate i) + offset n i| ≤ 1 / (n : ℝ) := by
  obtain ⟨hq,_,ha,_⟩ := w.den.mem_windows.mp hi
  have hp : (0 : ℝ) < i.1 := by exact_mod_cast hq
  by_cases h : i.2.1 = 0
  · simp [mate,h,offset,U,Rat.fareyDiscrepancy_zero_right]
  have hx : (i.2.1 : ℝ)/i.1 ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hp).mpr (by exact_mod_cast ha.le)⟩
  have he : (↑((mate i).2.1) : ℝ)/(mate i).1 = 1 - (i.2.1 : ℝ)/i.1 := by
    simp [mate,h,Nat.cast_sub ha.le]
    field_simp
  rw [offset,offset,he]
  exact reflect_U w.order hx

theorem RangeBound.time (w : RangeBound n Q L) (ht : t ∈ Icc (0 : ℝ) (spanT Q)) :
    t/n ∈ Icc (0 : ℝ) 1 ∧ t/n ≤ 1/Q := by
  have he := (div_le_div_of_nonneg_right ht.2 w.npos.le).trans w.width
  exact ⟨⟨div_nonneg ht.1 w.npos.le,he.trans ((div_le_one w.qpos).mpr w.ge)⟩,he⟩

theorem RangeBound.increment (w : RangeBound n Q L) (hi : i ∈ windowsAt Q)
    (ht : t ∈ Icc (0 : ℝ) (spanT Q)) :
    |orient n i t - offset n i - baseHeight n i t| ≤ (t/n)*L + 1/n := by
  obtain ⟨hq,_,ha,hc⟩ := w.den.mem_windows.mp hi
  have hy := (w.time ht).1
  have h₀ := (U_increment w.order hq hc ha hy).trans (mul_le_mul_of_nonneg_left w.log hy.1)
  have he := reflect_U w.order (w.frame.base_mem ha ht)
  rw [orient,offset,baseHeight,w.den.point_eq hi]
  split
  · rw [abs_le]
    constructor <;> linarith [(abs_le.mp h₀).1,(abs_le.mp h₀).2,
      (abs_le.mp he).1,(abs_le.mp he).2]
  · exact h₀.trans (le_add_of_nonneg_right (by positivity))

theorem RangeBound.deviation (w : RangeBound n Q L) (hi : i ∈ windowsAt Q)
    (ht : t ∈ Icc (0 : ℝ) (spanT Q)) :
    |orient n i t - baseHeight n i t| ≤ 10*(L/Q) := by
  obtain ⟨hq,hb,ha,hc⟩ := w.den.mem_windows.mp hi
  have ho : |offset n i| ≤ 8*(L/Q) := w.center_height hq hc ha.le (by linarith [w.ge])
  have hv := w.increment hi ht
  have hd : t/n*L ≤ L/Q := (mul_le_mul_of_nonneg_right (w.time ht).2 w.lpos.le).trans_eq (by ring)
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp ho).1,(abs_le.mp ho).2,(abs_le.mp hv).1,
    (abs_le.mp hv).2,w.tiny.trans w.dim]

end FareyFourthMoment
