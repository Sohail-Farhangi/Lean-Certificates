module

public import PCoeff.DefectLocate

/-! # Accounting for the last rectangle above its roof -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

variable (h : Room m x z d g) (Z : Floor W p x z d P)

omit [MeasurableEq X] [IsFiniteMeasure μ]
namespace Room
include h Z


theorem last_edge (he : e ∈ Ioc 0 d) (hu : u ∈ Ico 0 (x m.b)) (hu' : e ≤ u)
    (hy : y ∈ Ico (roof p z m.b) (7*g)) :
    P (L p x m.b+u) y ∉ clash W (-e) (-e) := by
  let t := y - roof p z m.b
  have ht : 0 ≤ t := sub_nonneg.mpr hy.1
  have ht' : t < 3*g := by unfold t; linarith only [hy.2,h.tall m.b]
  have hh : u ∈ base x := by
    apply piece_subset_base Z.valid.2.1 (fun j ↦ (Z.valid.2.2 j).2) Z.widths m.b
    simpa [piece,m.axis.2.2.2,position] using hu
  have h₁ := Z.over _ _ hu t
  rw [show roof p z m.b + t = y by unfold t; ring,
    show R p x m.b = 0 by simp [R,m.axis.2.2.2,position],zero_add] at h₁
  rw [h₁]
  refine h.across_base Z hh ⟨sub_nonneg.mpr hu',(sub_lt_self _ he.1).trans hh.2⟩
    ⟨?_,?_⟩ ⟨?_,?_⟩ <;> linarith only [ht,ht',he.1,he.2,h.small,h.good]

end Room

end Defect

end PMix.Fixed
