module

public import PCoeff.FabricInfinite

/-! # Every invariant countable-graph joining of the two motions is diagonal -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

namespace Sheet
variable (B : Sheet k)

open PMix.Sectors.Motion Defect
variable {s v : ℝ}

variable (hn : ¬Order.Flat B.row) (hs : Edge.Separated B.row (height B.row B.z))
  (hd : Order.Distinct B.row B.b B.w B.d)
include hn hs hd


theorem graph_law {ν : Measure (B.Points × B.Points)} [IsFiniteMeasure ν]
    (hp : ∀ a, MeasurePreserving (Prod.map (B.H.move a) (B.H.move a)) ν ν)
    (vp : ∀ b, MeasurePreserving (Prod.map (B.V.move b) (B.V.move b)) ν ν)
    {F : ℕ → B.Points → B.Points} (hf : ∀ n, Measurable (F n))
    (hc : ∀ᵐ p ∂ν, ∃ n, p.2 = F n p.1) :
    ∀ᵐ p ∂ν, p.1 = p.2 := by
  have := B.std
  have := B.countable
  exact joining_diagonal (g:=B.action)
    (run_measurable (by rintro (a|b); exact B.horizontal_meas a.val; exact B.vertical_meas b.val))
    (run_preserving (by rintro (a|b); exact hp a.val; exact vp b.val)) hf hc B.shifts
    (Eventually.of_forall fun p ↦ Triad.region B.shifts (B.many hn hs hd p.2))

end Sheet

end Fabric

end PMix.Fixed
