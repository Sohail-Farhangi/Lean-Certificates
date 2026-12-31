module

public import PCoeff.TravelRead
public import PCoeff.ReturnGauge

/-! # Identifying the cylinders with the full projective branches -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)

open Radial Radial.Upper PMix.SectionMap
variable {x y z : Space k}

open PMix.Tree PMix.Tree.Branches
variable {a δ c : ℝ}


def Cut.br (C : Cut r A J) : Branches (Gaps r A J) (Space k) :=
  letI := C.ne
  returnBranches C.left C.right C.lp

theorem Cut.constants : ∃ δ c : ℝ,
    C.br.LinearBranches returnMatrix δ ∧ C.br.UniformRows returnMatrix c δ :=
  letI := C.ne
  return_constants C.left C.right C.lp C.rp

theorem Cut.base : C.br.base = slice J := rfl

include C in
theorem Cut.proj (w : Block r A J n) :
    project (product ℝ (spell w)) '' slice J = tile w :=
  letI := C.ne
  (C.loop w).slice_project C.right

theorem matrix_eq (w : Block r A J n) :
    wordMatrix returnMatrix (List.ofFn w) = product ℝ (spell w) :=
  (product_expand _).symm

theorem Cut.tile_eq (w : Block r A J n) :
    tile w = C.br.U (List.ofFn w) := by
  obtain ⟨_,_,H,_⟩ := C.constants
  rw [← H.image,matrix_eq, C.base,C.proj]

include C in
theorem Cut.contained (w : Block r A J n) : tile w ⊆ slice J := by
  rw [C.tile_eq]
  exact C.br.U_subset _

theorem Cut.base_pos : 0 < coneVolume k C.br.base :=
  letI := C.ne
  C.right.slice_volume

theorem Cut.branch_cover :
    C.br.base ≤ᵐ[coneNormal C.br.base] ⋃ i, C.br.U [i] := by
  have : NeZero k := C.ne
  obtain ⟨N,H⟩ := C.access
  exact H.return_cover C.left C.right C.lp

end Return

end PMix.Fixed
