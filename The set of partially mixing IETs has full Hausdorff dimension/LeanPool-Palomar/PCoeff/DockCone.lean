module

public import PCoeff.DockRescale
public import PCoeff.DockCover

/-! # Events invariant under independent scaling of the coordinates -/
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


structure Event (F : Set (Space k × Space k)) : Prop where
  meas : MeasurableSet F
  scale : ∀ {x z : Space k} (s t : ℝ), 0 < s → 0 < t →
    ((s • x,t • z) ∈ F ↔ (x,z) ∈ F)

def unit (p : Rows (Fin k)) (F : Set (Space k × Space k)) :=
  {a ∈ F | pairing (row p) a.1 a.2 ∈ Ioc (0:ℝ) 1}

theorem event_unit (p : Rows (Fin k)) (hf : Event F) : Shell.Stable (unit p F) := by
  constructor
  · exact hf.meas.inter (measurableSet_Ioc.preimage pairing_cont.measurable)
  rintro t ht ⟨x,z⟩ ⟨ha,hb⟩
  refine ⟨(hf.scale _ _ ht (inv_pos.mpr ht)).2 ha,?_⟩
  simp only [Shell.dilate_apply,pairing,map_smul,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,mul_inv_cancel_left₀ ht.ne']
  exact hb

theorem Port.stable (d : Port r A J p) (C : Return.Cut r A J) :
    Shell.Stable d.cell := by
  refine ⟨(d.open_cell C).measurableSet,?_⟩
  intro t ht a ha
  exact ⟨raw_smul ha.1 ht,past_smul ha.2 (inv_pos.mpr ht)⟩

def Port.event (d : Port r A J p) (F : Set (Space k × Space k)) :=
  {a : Space k × Space k | a.1 ∈ raw (marked A J d.gap.val) ∧ shift d.start a ∈ F}

theorem Port.event_meas (d : Port r A J p) (C : Return.Cut r A J) (hf : Event F) :
    MeasurableSet (d.event F) :=
  (((marked_walk C.left C.right d.gap.property.1).raw_open.measurableSet).preimage
    measurable_fst).inter (hf.meas.preimage (shift_volume d.left).measurable)

end Dock
end PMix.Fixed
