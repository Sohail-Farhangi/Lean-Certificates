module

public import PCoeff.DockOrigin
public import PCoeff.DockJoint
public import PCoeff.DockMass

/-! # Intermediate section mass in terms of a single split event -/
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

open Sector
variable {a : Space k × Space k} {P : Space k × Space k → ℝ}


theorem Port.mass (d : Port r A J p) (C : Return.Cut r A J) (hs : Standard r)
    (hf : Event F) (hg : Shell.Gauge (admissible p ∩ unit p F) P) :
    volume (d.cell ∩ Shell.strip (unit p F) P) =
      normalizer r A J * pairedLaw r A J (d.event F) := by
  have hh := (shift_volume d.left).measure_preimage (d.strip_meas C hf).nullMeasurableSet
  rw [d.origin_eq C hs hf,single_mass C hs (d.event_meas C hf)] at hh
  have h₁ : Shell.Stable (d.cell ∩ unit p F) :=
    ⟨(d.stable C).meas.inter (event_unit p hf).meas,fun t ht _ ha ↦
      ⟨(d.stable C).inv _ ht ha.1,(event_unit p hf).inv _ ht ha.2⟩⟩
  have h₂ : Shell.Gauge (d.cell ∩ unit p F) P :=
    ⟨hg.meas,fun a ha ↦ hg.pos a ⟨d.inside C hs ha.1,ha.2⟩,hg.hom⟩
  rw [hh,← Shell.same h₁ h₂ (d.anchor_gauge C),Shell.strip,Shell.strip,inter_assoc]

end Dock
end PMix.Fixed
