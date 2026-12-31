module

public import PCoeff.PlantCode

/-! # The prescribed compact garden inside the open slice -/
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

variable (M : Margin r A J a)

open Suspend PMix.Marker
variable (hs : Standard r) (hc : Clean (A++J))

open Radial.Plant Radial.Site Radial.Charts
variable {ι : Type} [Fintype ι] {p₀ ε : ℝ} (F : Free (gauge C M) p₀ ι)
  (S : ℕ → Option (Bundle (Gaps r A J))) {E : List ι → ℕ → List ι → Prop}


def island (w : Bundle (Gaps r A J)) := C.br.closedImage (List.ofFn w.word)

theorem island_inside (w : Bundle (Gaps r A J)) :
    island C w ⊆ slice J := by
  have hh (l : List (Gaps r A J)) (h : 0 < l.length) : C.br.closedImage l ⊆ C.br.base := by
    cases l with
    | nil => simp at h
    | cons i l =>
      rintro _ ⟨z,hz,rfl⟩
      exact C.br.into i (C.br.act_maps l hz)
  exact hh _ (by rw [List.length_ofFn]; exact w.pos)

theorem tile_island (w : Bundle (Gaps r A J)) :
    tile w.word ⊆ island C w := by
  rw [C.tile_eq]
  exact Set.image_mono subset_closure

def garden (U : Set (Bundle (Gaps r A J))) :=
  insert C.br.nonempty.choose (⋃ w ∈ U, island C w)

theorem garden_inner (U : Set (Bundle (Gaps r A J))) :
    garden C U ⊆ slice J := by
  refine Set.insert_subset C.br.nonempty.choose_spec ?_
  exact Set.iUnion₂_subset fun w _ ↦ island_inside C w

theorem garden_compact {U : Set (Bundle (Gaps r A J))} (h : U.Finite) :
    IsCompact (garden C U) :=
  (h.isCompact_biUnion (fun w _ ↦ C.br.compact_closedImage (List.ofFn w.word))).insert _

end Return

end PMix.Fixed
