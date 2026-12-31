module

public import PCoeff.Prior
public import PCoeff.Suffix

/-! # The cut between two successive split occurrences -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Dock
open PMix.Rauzy Return PMix.Marker Suspend Radial Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {A J l v t b : List (Arrow (Fin k))} {x y z : Space k}
  {g : Gaps r A J} {F G : Set (Space k × Space k)}


@[ext]
structure Port (r : Rows (Fin k)) (A J : List (Arrow (Fin k))) (p : Rows (Fin k)) where
  start : List (Arrow (Fin k))
  rest : List (Arrow (Fin k))
  gap : Gaps r A J
  left : Walk r start p
  right : Walk p rest r
  complete : start ++ rest = Rauzy.segment A J gap.val
  unfinished : rest ≠ []

instance : Countable (Port r A J p) :=
  Function.Injective.countable (f:=fun d : Port r A J p ↦ (d.start,d.rest,d.gap)) (by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Port.ext h.1 h.2.1 h.2.2)

namespace Port

def cell (d : Port r A J p) := raw (d.rest ++ J) ×ˢ past r (A ++ d.start)

theorem open_cell (d : Port r A J p) (C : Return.Cut r A J) : IsOpen d.cell :=
  (d.right.append C.right).raw_open.prod (past_open _ _)

theorem origin (d : Port r A J p) (hx : x ∈ raw (d.rest ++ J)) :
    product ℝ d.start *ᵥ x ∈ raw (marked A J d.gap.val) := by
  rw [marked,← d.complete,List.append_assoc,raw_append]
  exact ⟨x,hx,rfl⟩

end Port

end Dock
end PMix.Fixed
