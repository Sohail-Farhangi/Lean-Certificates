module

public import PMix.WeakInvariant

/-! # A varying map on both coordinates of a pair -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace PMix.Weak

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f : ℕ → X → Y} {g : X → Y}

theorem Approaches.pair [FirstCountableTopology X] {p : X × X}
    (h : Approaches f g p.1) (k : Approaches f g p.2) :
    Approaches (fun j ↦ Prod.map (f j) (f j)) (Prod.map g g) p := by
  unfold Approaches at h k
  apply by_seq
  intro a ha v hv
  exact (h.comp (ha.prodMk hv.fst_nhds)).prodMk_nhds (k.comp (ha.prodMk hv.snd_nhds))

end PMix.Weak
