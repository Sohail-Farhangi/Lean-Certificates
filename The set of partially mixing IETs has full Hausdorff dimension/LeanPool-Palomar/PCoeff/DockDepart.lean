module

public import PCoeff.DockEnter
public import PCoeff.DockRadial

/-! # Every admissible suspension along a recurrent future has a next split -/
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


theorem depart (C : Return.Cut r A J) (hp : p.Valid) (hx : x ∈ seen r (A++J) p)
    (hz : z ∈ interior (Suspend.cone p)) : ∃ v, Earliest r A J p x z v := by
  obtain ⟨v,hv,hy⟩ := mem_seen.mp hx
  apply earliest
  refine ⟨v++A,hv.append C.left,?_,?_,?_⟩
  · simp [left_ne C]
  · rwa [List.append_assoc]
  rw [undo_append hv C.left]
  exact past_now C.left (undo_inside hv hp hz)

def admissible (p : Rows (Fin k)) :=
  {a : Space k × Space k | (∀ i, 0 < a.1 i) ∧ a.2 ∈ interior (Suspend.cone p)}

theorem adm_open (p : Rows (Fin k)) : IsOpen (admissible p) := by
  have hx : IsOpen {x : Space k | ∀ i, 0 < x i} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply i)
  exact hx.prod isOpen_interior

end Dock
end PMix.Fixed
