module

public import PCoeff.MoorStart
public import PCoeff.PlumeBins

/-! # A dyadic label for a scale and its reciprocal -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}



namespace Basin
open Cavity Plume
variable {D : ProbeSpace k} {P : Module.End ℝ (Space k)} {Q : Space k}

namespace Moor
variable {G : Set (Joint k)} {Y V₀ : Space k} {S : Finset (Fin k)} {K : ℝ}

variable {N : ℕ} {L : Tags k N}


def gauge (L : Tags k N) : Space k :=
  fun m ↦ 2^(L.2 m).val / 2^(L.1 m).val

theorem gauge_pos (L : Tags k N) (m) : 0 < gauge L m := by
  unfold gauge; positivity

structure Graded (L : Tags k N) (v : Space k) : Prop where
  pos : ∀ m, 0 < v m
  small : ∀ m, Band (v m)⁻¹ (L.1 m)
  large : ∀ m, Band (v m) (L.2 m)
  high : N = 0 ∨ ∃ m, k*N < max (L.1 m).val (L.2 m).val

theorem graded_exists (i : Fin k) (hv : ∀ m, 0 < v m) : ∃ N, ∃ L : Tags k N, Graded L v := by
  have h : ((fun m ↦ (v m)⁻¹),v) ∈ ⋃ n, bins k n := by rw [bins_cover i]; trivial
  obtain ⟨n,L,hL,he⟩ := mem_iUnion.mp h
  exact ⟨n,L,hv,fun m ↦ (hL m).1,fun m ↦ (hL m).2,he⟩

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
