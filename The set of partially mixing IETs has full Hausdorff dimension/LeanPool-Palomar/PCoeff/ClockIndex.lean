module

public import PCoeff.ClockOrigin

/-! # Transport of the width dimension through the fixed prelude -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Clock
open PMix.Rauzy Suspend Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {l v : List (Arrow (Fin k))}
  {x y z : Fin k → ℝ} {i j : Fin k} {a b t : ℝ} {u w : List (Fin k)}

open SectionMap
namespace Origin
variable (O : Origin r) {g : Bool} {s : Set (Fin k → ℝ)}


theorem dim_index (hs : s ⊆ simplex k) : dimH (O.reindex '' s) = dimH s := by
  have hp := dimH_project_of_leftInverse
    (nonsing_inv_mul (product ℝ O.path) (by rw [O.walk.det_product]; exact isUnit_one))
    (s:=s) (fun x hx ↦ ⟨(hs hx).2,
      (mass_pos O.walk.positiveColumns.col (hs hx)).ne'⟩)
  change dimH (((fun y : Fin k → ℝ ↦ y ∘ O.σ) ∘ O.startAt) '' s) = _
  rw [Set.image_comp,(Order.label_dist O.σ).dimH_image]
  exact hp

end Origin

end Clock

end PMix.Fixed
