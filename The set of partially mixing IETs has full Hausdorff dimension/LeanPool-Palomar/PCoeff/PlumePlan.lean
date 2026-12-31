module

public import PCoeff.PlumeReflect

/-! # Two distinguished labels and a nonempty residual set -/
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

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}


namespace Plume
open Cavity

structure Plan (k : ℕ) where
  win : Fin k
  main : Fin k
  rare : Finset (Fin k)
  pivot : Fin k
  mem : pivot ∈ rare
  ne : main ≠ win
  clear : win ∉ rare
  away : main ∉ rare

namespace Plan
variable (P : Plan k)

def outer : Finset (Fin k) := (Finset.univ.erase P.win).erase P.main

def rest : Finset (Fin k) := P.outer \ P.rare

theorem rare_sub : P.rare ⊆ P.outer := by
  intro m hm
  simp [outer,show m ≠ P.win by rintro rfl; exact P.clear hm,
    show m ≠ P.main by rintro rfl; exact P.away hm]

theorem pivot_outer : P.pivot ∈ P.outer := P.rare_sub P.mem

theorem merge (z : Fin k → ℝ) :
    (∑ m ∈ P.rest, z m) = (∑ m ∈ P.outer, z m) - ∑ m ∈ P.rare, z m := by
  exact eq_sub_of_add_eq (Finset.sum_sdiff P.rare_sub)

theorem outer_at (m : Fin k) : m ∈ P.outer ↔ m ≠ P.main ∧ m ≠ P.win := by
  simp [outer]

end Plan

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
