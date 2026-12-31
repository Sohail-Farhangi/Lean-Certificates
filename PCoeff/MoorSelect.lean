module

public import PCoeff.MoorPrefix

/-! # Choosing a projection or a row prefix at each label -/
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


def cutscreen (p : Rows (Fin k)) (h : i ≠ j) : Screen k where
  i := i
  j := j
  ne := h
  first := fun m ↦ if InteriorAt p i j m then readFlag p.bottom m else LinearMap.proj i
  last := fun m ↦ if InteriorAt p i j m then readFlag p.top m else LinearMap.proj j
  core₁ := by
    intro m
    split
    next hh => exact hh.2.1
    simp
  core₂ := by
    intro m
    split
    next hh => exact hh.2.2.2.1
    simp
  skip₁ := by
    intro m
    apply free_of_zero
    split
    next hh => exact hh.2.2.1
    simp [h]
  skip₂ := by
    intro m
    apply free_of_zero
    split
    next hh => exact hh.2.2.2.2
    simp [h.symm]

def scheme (p : Rows (Fin k)) : Scheme p := fun q I ↦ cutscreen q.val I.property

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed
