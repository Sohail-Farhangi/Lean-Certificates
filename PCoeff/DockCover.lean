module

public import PCoeff.DockDepart
public import PCoeff.DockPrevious

/-! # All proper first-return cuts form an almost-everywhere partition -/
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


theorem cover (C : Return.Cut r A J) (hs : Standard r) (hc : Clean (A++J)) (hp : Reach r p) :
    ∀ᵐ a ∂volume, a ∈ admissible p → ∃ d : Port r A J p, a ∈ d.cell := by
  rw [Measure.volume_eq_prod]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (arrival C hp),
    Measure.quasiMeasurePreserving_snd.ae (previous C hs hc p)] with a hx hz
  intro ha
  have hv := hp.valid hs.1
  obtain ⟨v,h⟩ := depart C hv (hx ha.1) ha.2
  obtain ⟨g,hg⟩ := hz v h.walk h.rear
  exact h.port C hs.1 hv ha.2 hg

theorem Port.inside (d : Port r A J p) (C : Return.Cut r A J) (hs : Standard r) :
    d.cell ⊆ admissible p := by
  intro a ha
  refine ⟨((d.right.append C.right).mem_raw.mp ha.1).choose_spec.positive,?_⟩
  have he := undo_inside (C.left.append d.left) hs.1
    (show product ℝ (A++d.start) *ᵥ a.2 ∈ interior (Suspend.cone r) from ha.2)
  rwa [cancel' (C.left.append d.left)] at he

end Dock
end PMix.Fixed
