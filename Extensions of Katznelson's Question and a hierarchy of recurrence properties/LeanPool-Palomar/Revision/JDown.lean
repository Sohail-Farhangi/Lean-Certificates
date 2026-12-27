module
public import Revision.JBetween

/-! Descend the relative pseudometric to a continuous metric on pairs in the refined quotient. -/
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

namespace Gauge
variable {A} (g : A.Gauge)
theorem down (h : T.Minimal) : ContinuousOn (uncurry g.metric)
    {z : g.fine.Out × g.fine.Out | g.between z.1 = g.between z.2} := by
  let B := {z : g.fine.Out × g.fine.Out | g.between z.1 = g.between z.2}
  let Z := {p : X × X | A.r p.1 p.2}
  have := g.fine.haus h
  have : CompactSpace Z := isCompact_iff_compactSpace.mp A.closed.isCompact
  let f : Z → B := fun p =>
    ⟨(g.fine.send p.val.1,g.fine.send p.val.2),(A.same _ _).mpr p.property⟩
  have hf : Continuous f :=
    ((g.fine.cont.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (g.fine.cont.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  have hs : Surjective f := by
    rintro ⟨⟨x,y⟩,hx⟩
    obtain ⟨u,rfl⟩ := g.fine.onto x
    obtain ⟨v,rfl⟩ := g.fine.onto y
    exact ⟨⟨(u,v),(A.same _ _).mp hx⟩,rfl⟩
  rw [continuousOn_iff_continuous_domRestrict,(hf.isClosedMap.isQuotientMap hf hs).continuous_iff]
  exact (continuousOn_iff_continuous_domRestrict.mp g.cont).congr fun p =>
    (g.formula p.property).symm

end Gauge

end Kin

end Katznelson.Hull
end
