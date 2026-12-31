module

public import PCoeff.ChartMap
public import PCoeff.Observed

/-! # The Borel image of any family of exit events -/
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

open PMix.Fixed.Clock
variable {d : ℝ}

open Edge PMix.Fixed.Clock.Score
variable {B u b : ℝ} {f : Space k} {w : Block r A J n}

open PMix.Fixed.Order
variable {g : Gaps r A J} {H : Block r A J 1} {i j : Fin k}


variable (hb : Bent r) (hw : Swept r A)
open Traverse
variable {x' y' : Space k} {ε ρ : ℝ} {o : Fin k}


open PMix.Fixed.Mosaic

open scoped Classical


def imageEvents (r : Rows (Fin k)) (A J : List (Arrow (Fin k)))
    (E : Block r A J 1 → Set (Space k × Space k)) :=
  ⋃ w : Block r A J 1, (fun z ↦ (widthMap w z.1,z.2)) ''
    ((slice J ×ˢ inlet r A) ∩ E w)

include C hs in
theorem image_meas {E : Block r A J 1 → Set (Space k × Space k)}
    (he : ∀ w, MeasurableSet (E w)) : MeasurableSet (imageEvents r A J E) := by
  apply MeasurableSet.iUnion
  intro w
  have hm := ((breadth_patch C).meas.prod (inlet_patch C hs).meas).inter (he w)
  exact hm.image_of_measurable_injOn
    (((width_meas w).comp measurable_fst).prodMk measurable_snd)
    ((block_inj C w).mono inter_subset_left)

theorem observed_form {E : Block r A J 1 → Set (Space k × Space k)} (D : Detector r A J)
    (hh : ∀ w : Block r A J 1, ∀ x ∈ slice J, ∀ y ∈ inlet r A,
      (x,y) ∈ E w ↔ D u (w 0) x y) : observed D u = imageEvents r A J E := by
  ext z
  constructor
  · rintro ⟨hz,w,x,hx,hw,hd⟩
    exact mem_iUnion.mpr ⟨w,(x,z.2),⟨⟨hx,hz⟩,(hh w _ hx _ hz).2 hd⟩,Prod.ext hw rfl⟩
  intro hz
  obtain ⟨w,⟨x,y⟩,⟨⟨hx,hy⟩,he⟩,rfl⟩ := mem_iUnion.mp hz
  exact ⟨hy,w,x,hx,rfl,(hh w x hx y hy).1 he⟩

end Return
end PMix.Fixed
