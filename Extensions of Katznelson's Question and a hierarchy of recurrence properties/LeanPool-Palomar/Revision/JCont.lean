module
public import Revision.JPrice

/-! Continuity on the fiber relation by descending from pairs of Ellis elements. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X}
  [Fact (Drive.Distal T)]
namespace Kin
variable (A : Kin T)

namespace Device
variable {A} (D : A.Device)

theorem continuous (h : T.Minimal) : ContinuousOn (uncurry (D.costAt h))
    {z : X × X | A.r z.1 z.2} := by
  let B := {z : X × X | A.r z.1 z.2}
  let Z := {p : E T × E T | A.r (p.1.val D.o) (p.2.val D.o)}
  have hc : Continuous (fun p : E T × E T => (p.1.val D.o,p.2.val D.o)) :=
    ((ellis_eval T D.o).comp continuous_fst).prodMk ((ellis_eval T D.o).comp continuous_snd)
  have : CompactSpace Z := isCompact_iff_compactSpace.mp (A.closed.preimage hc).isCompact
  let f : Z → B := fun p => ⟨(p.val.1.val D.o,p.val.2.val D.o),p.property⟩
  have hf : Continuous f := (hc.comp continuous_subtype_val).subtype_mk _
  have hs : Surjective f := by
    rintro ⟨⟨x,y⟩,hx⟩
    obtain ⟨p,rfl⟩ := ellis_onto h D.o x
    obtain ⟨q,rfl⟩ := ellis_onto h D.o y
    exact ⟨⟨(p,q),hx⟩,rfl⟩
  let d : Z → A.loops D.o :=
    fun p => ⟨p.val.1⁻¹*p.val.2,(A.loop_iff _ _ _).mpr p.property⟩
  have hd : Continuous (fun p => project (A.loops D.o) (d p)) :=
    (phi_quot.continuous.comp continuous_subtype_val).subtype_mk _
  have hu : Continuous (fun p => D.weight (d p)) :=
    D.cost.cont.comp (QuotientGroup.continuous_mk.comp hd)
  rw [continuousOn_iff_continuous_domRestrict,(hf.isClosedMap.isQuotientMap hf hs).continuous_iff]
  refine hu.congr fun p => ?_
  change D.weight (d p) = D.costAt h (p.val.1.val D.o) (p.val.2.val D.o)
  rw [D.canonical,price,dite_eq_left (show A.r (p.val.1.val D.o) (p.val.2.val D.o) from p.property)]

end Device

end Kin

end Katznelson.Hull
end
