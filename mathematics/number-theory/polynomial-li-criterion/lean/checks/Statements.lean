-- SPDX-License-Identifier: CC-BY-4.0
import PolynomialLiCriterion.Core

/-!
Independent formulations for comparison against the public theorems. This
file imports the standard-axiom modules only. It unfolds the sampling, signs,
normalization, multiplicities and density in the variables used in the paper.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warn.sorry true
set_option warningAsError true

open PolynomialLi MathPapers.MertensFareyLi Filter Polynomial Topology
open scoped ComplexConjugate
noncomputable section
namespace StatementCheck

def RH : Prop := ∀ s : ℂ, riemannZeta s = 0 → (¬ ∃ j : ℕ, s = -2 * (j + 1)) →
  s ≠ 1 → s.re = 1/2

abbrev Z := Σ ρ : Complex.ZetaZeroSupport, Fin (Complex.zetaZeroMult ρ)
def w (i : Z) := 1 - 1 / (i.1 : ℂ)
def L (n : ℕ) := ∑' i : Z, (1 - w i ^ n).re
def G (z : ℂ) := (1-z)⁻¹ ^ 2 * logDeriv TauCeti.LFunctions.zetaEntireCompletion ((1-z)⁻¹)
def a (P : ℤ[X]) (k : ℕ) := (P.eval (k : ℤ)).toNat

def count (A : ℕ → Prop) (s N : ℕ) : ℕ := by
  classical
  exact ((Finset.Ioc s (s+N)).filter A).card

def density (A : ℕ → Prop) : ℝ :=
  liminf (fun N ↦ (count A 0 N : ℝ) / N) atTop

def negative (P : ℤ[X]) (M c : ℝ) (k : ℕ) : Prop :=
  0 < k ∧ 0 < P.eval (k : ℤ) ∧ L (a P k) < -c * M ^ (a P k)

def modular (P : ℤ[X]) : Prop :=
  ∀ m : ℕ, 1 < m → ∃ j : ℤ, (m : ℤ) ∣ P.eval j

example : RH = RiemannHypothesis := rfl
example : liCoeff = L := rfl
example (n : ℕ) : Summable (fun i : Z ↦ (1 - w i ^ n).re) := summable_liRealTerm n
example (n : ℕ) : (L (n+1) : ℂ) = iteratedDeriv n G 0 / (n.factorial : ℂ) :=
  liCoeff_succ_eq_iteratedDeriv n

example (m : ℕ) (hm : 0 < m) :
    (L m : ℂ) = iteratedDeriv m
      (fun s : ℂ ↦ s^(m-1) * Complex.log (TauCeti.LFunctions.zetaEntireCompletion s)) 1 /
        ((m-1).factorial : ℂ) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact liCoeff_eq_derivative_at_one n

example {ι : Type} (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    {U : Set (ι → ℂ)} (hU : U ∈ 𝓝 1) :
    0 < density (fun k : ℕ ↦ (fun i ↦ z i ^ (k^2)) ∈ U) :=
  square_recurrence z hz hU

example : RH ↔ ∀ᶠ k : ℕ in atTop, 0 < k^2 → 0 ≤ L (k^2) := square_criterion

example (hn : ¬ RH) : ∃ M : ℝ, 1 < M ∧ IsGreatest (Set.range fun i ↦ ‖w i‖) M ∧
    0 < density (fun k : ℕ ↦ 0 < k ∧ L (k^2) < -(1/2) * M^(k^2)) := by
  obtain ⟨M,_,h,_,hd⟩ := square_failure hn
  exact ⟨M,h.large,h.greatest,hd⟩

example (P : ℤ[X]) (hd : 0 < P.natDegree) (hl : 0 < P.leadingCoeff) (h0 : P.eval 0 = 0) :
    RH ↔ ∀ᶠ k : ℕ in atTop, 0 < P.eval (k : ℤ) → 0 ≤ L (a P k) :=
  polynomial_li_criterion P hd hl h0

example (hr : RH) (P : ℤ[X]) (k : ℕ) (hk : 0 < P.eval (k : ℤ)) : 0 < L (a P k) :=
  polynomial_pos_of_rh hr P k hk

example (P : ℤ[X]) (hd : 0 < P.natDegree) (hl : 0 < P.leadingCoeff) (hm : modular P) :
    RH ↔ ∀ᶠ k : ℕ in atTop, 0 < a P k → 0 ≤ L (a P k) :=
  modular_criterion P hd hl hm

example (hn : ¬ RH) :
    ∃ (M : ℝ) (F : Finset Z), 1 < M ∧ IsGreatest (Set.range fun i ↦ ‖w i‖) M ∧
      (∀ i, i ∈ F ↔ ‖w i‖ = M) ∧ 0 < F.card ∧
      (∀ d : ℝ, F.card < d → ∀ᶠ n in atTop, |L n| < d * M^n) ∧
      ∀ P : ℤ[X], 0 < P.natDegree → 0 < P.leadingCoeff → modular P →
        (∀ c : ℝ, c < F.card →
          (∃ B : ℕ, 0 < B ∧ (∀ s N : ℕ, N / B ≤ count (negative P M c) s N) ∧
            1 / (B : ℝ) ≤ density (negative P M c)) ∧
          0 < density (negative P M c)) ∧
        limsup (fun k ↦ -L (a P k) / M^(a P k)) atTop = (F.card : ℝ) ∧
        limsup (fun k ↦ (max 1 (-L (a P k))) ^ ((a P k : ℝ)⁻¹)) atTop = M := by
  obtain ⟨M,F,h,hf⟩ := modular_failure hn
  refine ⟨M,F,h.large,h.greatest,h.mem,h.nonempty.card_pos,
    fun _ hd ↦ h.uniform_upper zeta_admissible hd,?_⟩
  intro P hd hl hm
  have H := hf P hd hl hm
  refine ⟨?_,H.amplitude,H.rate⟩
  intro c hc
  have he : negative P M c = Bad liCoeff (index P) M c := by
    funext k
    simp only [negative, Bad, index_pos_iff]
    rfl
  rw [he]
  obtain ⟨B,hB,hcount⟩ := (H.gaps c hc).blocks
  exact ⟨⟨B,hB,hcount,density_of_blocks hB hcount⟩,H.density c hc⟩

def general {ι : Type} (ρ : ι → ℂ) (n : ℕ) :=
  ∑' i, (1 - (1 - 1 / ρ i) ^ n).re

example (P : ℤ[X]) (hd : 0 < P.natDegree) (hl : 0 < P.leadingCoeff) :
    (∀ {ι : Type} (ρ : ι → ℂ), (∀ i, ρ i ≠ 0) →
      (∀ i, ∃ j, (ρ j).re = 1 - (ρ i).re) →
      Summable (fun i ↦ (1 + |(ρ i).re|) / (1 + ‖ρ i‖)^2) →
      ((∀ᶠ k : ℕ in atTop, 0 < a P k → 0 ≤ general ρ (a P k)) ↔
        ∀ i, (ρ i).re = 1/2)) ↔ modular P :=
  universal_iff_modular P hd hl

example (P : ℤ[X]) (m : ℕ) (hm : 1 < m) (hmiss : ∀ j : ℤ, ¬ (m : ℤ) ∣ P.eval j) :
    ∃ ρ : Bool × Bool × ZMod m → ℂ, (∀ i, 0 < (ρ i).re ∧ (ρ i).re < 1) ∧
      (∀ i, (ρ i).im ≠ 0) ∧ (∃ e : Equiv.Perm _, ∀ i, ρ (e i) = 1 - ρ i) ∧
      (∃ e : Equiv.Perm _, ∀ i, ρ (e i) = conj (ρ i)) ∧ (∀ i, (ρ i).re ≠ 1/2) ∧
      ∀ k : ℕ, 0 < a P k → general ρ (a P k) = 4 * (m : ℝ) := by
  obtain ⟨ρ,h,hoff,hval⟩ := finite_obstruction hm hmiss
  exact ⟨ρ,h.strip,h.nonreal,h.reflection,h.conjugation,hoff,hval⟩

example {ι : Type} (v : ι → ℂ) (M : ℝ) (F : Finset ι) (hM : 1 < M)
    (hmax : IsGreatest (Set.range fun i ↦ ‖v i‖) M) (hF : ∀ i, i ∈ F ↔ ‖v i‖ = M)
    (h1 : Summable (fun i ↦ |(1-v i).re|)) (h2 : Summable (fun i ↦ ‖1-v i‖^2))
    (P : ℤ[X]) (hd : 0 < P.natDegree) (hl : 0 < P.leadingCoeff) (x : ℝ) :
    MapClusterPt x atTop (fun k ↦ -(∑' i, (1-v i ^ a P k).re) / M^(a P k)) ↔
      x ∈ closure (Set.range fun j : ℤ ↦ ∑ i ∈ F, ((v i / (M : ℂ)) ^ P.eval j).re) :=
  Dominant.cluster_iff (w := v) (M := M) (F := F) ⟨hM,hmax,hF⟩ ⟨h1,h2⟩ hd hl x

end StatementCheck
