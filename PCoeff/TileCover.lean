module

public import PCoeff.ReturnBranch

/-! # The full disjoint cover at every finite word length -/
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


include C in
theorem Cut.disjoint (n : ℕ) :
    Pairwise (Function.onFun Disjoint (fun w : Block r A J n ↦ tile w)) := by
  intro w v h
  change Disjoint (tile w) (tile v)
  rw [C.tile_eq,C.tile_eq]
  refine C.br.U_disjoint (by simp) fun he ↦ h ?_
  exact List.ofFn_injective he

include C in
theorem Cut.meas (w : Block r A J n) : MeasurableSet (tile w) := by
  obtain ⟨_,_,H,_⟩ := C.constants
  rw [C.tile_eq]
  exact C.br.U_measurable H.compact _

theorem Cut.cover (n : ℕ) :
    C.br.base ≤ᵐ[coneNormal C.br.base] ⋃ w : Block r A J n, tile w := by
  obtain ⟨_,_,H,_⟩ := C.constants
  have h := C.br.cover_words _ C.branch_cover (H.null_images C.base_pos) n
  filter_upwards [h] with x hx hb
  obtain ⟨⟨w,hw⟩,hu⟩ := mem_iUnion.mp (hx hb)
  subst n
  apply mem_iUnion.mpr
  exact ⟨w.get,by rw [C.tile_eq,List.ofFn_get]; exact hu⟩

end Return

end PMix.Fixed
