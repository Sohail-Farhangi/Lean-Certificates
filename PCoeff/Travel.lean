module

public import PCoeff.Visits
public import PCoeff.LateVisit

/-! # Consistent return labels and normalized coordinates at every cut -/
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


def Travel (r : Rows (Fin k)) (A J : List (Arrow (Fin k)))
    (ξ : ℕ → Gaps r A J) (X : ℕ → Space k) : Prop :=
  (∀ j, X j ∈ slice J) ∧ (∀ j, project (returnMatrix (ξ j)) (X (j+1)) = X j)

include C in
theorem travel_exists (hp : Reach r p) (hy : y ∈ simplex k) (he : y ∉ exceptional r A J) :
    ∃ ξ X, Travel r A J ξ X ∧ ∀ j, History p r y (X j) := by
  obtain ⟨x,hx⟩ := enter C hp hy he
  let U := visits p r J y
  have h : ∀ z : U, ∃ i : Gaps r A J, ∃ w : U,
      project (returnMatrix i) w.val = z.val := by
    intro z
    obtain ⟨i,w,hw,h'⟩ := advance C he z.property
    exact ⟨i,⟨w,hw⟩,h'⟩
  choose a f hf using h
  let Z : ℕ → U := fun n ↦ f^[n] ⟨x,hx⟩
  refine ⟨fun n ↦ a (Z n),fun n ↦ (Z n).val,
    ⟨fun n ↦ (Z n).property.1,fun n ↦ ?_⟩,fun n ↦ (Z n).property.2⟩
  change project (returnMatrix (a (Z n))) (Z (n+1)).val = (Z n).val
  rw [show Z (n+1) = f (Z n) by exact Function.iterate_succ_apply' _ _ _]
  exact hf _

end Return

end PMix.Fixed
