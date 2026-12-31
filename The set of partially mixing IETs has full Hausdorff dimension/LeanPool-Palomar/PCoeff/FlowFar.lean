module

public import PCoeff.FlowOne

/-! # No almost-perfect hit before clearing the first label -/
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

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


theorem Room.far (h : Room m x z d g)
    (ht : height p z ⬝ᵥ f < height p z m.a + d)
    (hs : |p.jump x ⬝ᵥ f| < d) :
    d ≤ Traverse.missed p x f := by
  refine (h.wide _).trans (Traverse.far_label m.axis.1
    (fun i ↦ h.pos.trans_le (h.wide i)) h.pos ?_ ht (hs.trans_le ?_))
  · intro i
    rw [height_roof]
    exact le_trans (by linarith only [h.small,h.good]) (h.tall i)
  apply le_trans _ (le_abs_self _)
  rw [Rows.jump,show position p.top x m.a = 0 by simp [m.axis.2.2.1,position],sub_zero]
  exact h.right _ m.axis.2.1

end Defect
end PMix.Fixed
