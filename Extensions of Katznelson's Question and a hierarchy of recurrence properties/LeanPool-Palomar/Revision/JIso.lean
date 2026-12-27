module
public import Revision.JDown
public import Revision.JBuild

/-! The new quotient is an isometric extension of the old one. -/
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

theorem isoOver (h : T.Minimal) : Drive.IsoOver g.fine.run A.run g.between := by
  refine ⟨g.factor.cont,g.factor.onto,g.factor.intertwine,g.metric,g.down h,?_,?_,?_,?_,?_⟩
  · intro x
    exact g.self _
  · intro x y he hn
    obtain ⟨u,rfl⟩ := g.fine.onto x
    obtain ⟨v,rfl⟩ := g.fine.onto y
    have hh := (A.same u v).mp he
    rw [g.formula hh]
    exact lt_of_le_of_ne (g.nn _ _ hh) (fun hk => hn ((g.fine.same _ _).mpr ⟨hh,hk.symm⟩))
  · intro x y he
    obtain ⟨u,rfl⟩ := g.fine.onto x
    obtain ⟨v,rfl⟩ := g.fine.onto y
    have hh := (A.same u v).mp he
    rw [g.formula hh,g.formula (A.eqv.symm hh),g.symm _ _ hh]
  · intro x y z he he'
    obtain ⟨u,rfl⟩ := g.fine.onto x
    obtain ⟨v,rfl⟩ := g.fine.onto y
    obtain ⟨w,rfl⟩ := g.fine.onto z
    have h1 := (A.same u v).mp he
    have h2 := (A.same v w).mp he'
    rw [g.formula (A.eqv.trans h1 h2),g.formula h1,g.formula h2]
    exact g.triangle _ _ _ h1 h2
  · intro i x y he
    obtain ⟨u,rfl⟩ := g.fine.onto x
    obtain ⟨v,rfl⟩ := g.fine.onto y
    have hh := (A.same u v).mp he
    change g.metric (g.fine.send (T i u)) (g.fine.send (T i v)) = _
    rw [g.formula (A.keep i u v hh),g.formula hh,g.iso]

end Gauge

end Kin

end Katznelson.Hull
end
