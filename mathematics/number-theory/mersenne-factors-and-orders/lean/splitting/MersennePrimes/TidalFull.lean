import MersennePrimes.TidalLimit
import MersennePrimes.JointShareFull
import ArtinPrimitiveRoots.Sieve.Density.B_DENSITY.Arithmetic

/-! Uniform asymptotics of the surviving prime weight in a moving window. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

noncomputable section
namespace MersennePrimes
open Real Finset Filter Topology
open scoped Classical

theorem tidalInput_full : ∃ C : ℝ, 0 < C ∧ TidalInput C := by
  obtain ⟨C,hc,hh⟩ := Erdos970.Mertens.E₁p.bounded
  refine ⟨C,hc,?_⟩
  intro n hn
  have he := hh n (by exact_mod_cast (show 1 ≤ n by omega))
  unfold Erdos970.Mertens.E₁p at he
  have hx : (Ioc 0 n).filter Nat.Prime = n.primesLE := by
    ext p
    rw [mem_filter,mem_Ioc,Nat.mem_primesLE]
    exact ⟨fun ⟨⟨_,hl⟩,hp⟩ ↦ ⟨hl,hp⟩, fun ⟨hl,hp⟩ ↦ ⟨⟨hp.pos,hl⟩,hp⟩⟩
  rwa [Nat.floor_natCast,hx] at he

theorem tidalLimit_full {H B : ℕ → ℕ} (ht : Tendsto H atTop atTop)
    (hu : Tendsto (fun n ↦ tidalSpan (H n) (B n)) atTop atTop)
    (hz : Tendsto (fun n ↦ tidalSpan (H n) (B n)/log (H n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ log (H n)*tidalGood (H n) (B n)/tidalSpan (H n) (B n)) atTop (𝓝 1) := by
  obtain ⟨C,hc,hm⟩ := tidalInput_full
  obtain ⟨L,hl,hi⟩ := jointBad_real_full
  exact tidalLimit hl hi hc hm ht hu hz

end MersennePrimes
