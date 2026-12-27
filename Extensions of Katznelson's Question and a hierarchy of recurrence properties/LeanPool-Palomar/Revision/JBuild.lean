module
public import Revision.JCont
public import Revision.JAxioms
public import Revision.JFine

/-! Each nontrivial closed invariant relation admits a nonzero continuous relative pseudometric. -/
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

def result (h : T.Minimal) : A.Gauge where
  d := D.costAt h
  cont := D.continuous h
  nn x y hr := by
    obtain ⟨p,rfl⟩ := ellis_onto h D.o x
    obtain ⟨q,rfl⟩ := ellis_onto h D.o y
    change A.r (p.val D.o) (q.val D.o) at hr
    rw [D.canonical,price,dite_eq_left hr]
    exact D.cost.nonneg _
  self _ := D.self _
  symm _ _ hr := D.symm _ _ (by rw [D.lift_spec,D.lift_spec]; exact hr)
  triangle _ _ _ hr hs := D.tri _ _ _ (by rw [D.lift_spec,D.lift_spec]; exact hr)
    (by rw [D.lift_spec,D.lift_spec]; exact hs)
  iso := D.isom h
  sep := by
    obtain ⟨k,hk⟩ := D.detects
    have hh : A.r ((1:E T).val D.o) (k.val.val D.o) := k.property
    refine ⟨_,_,hh,?_⟩
    rw [D.canonical,price,dite_eq_left hh]
    have he : (⟨(1:E T)⁻¹*k.val,(A.loop_iff _ _ _).mpr hh⟩ : A.loops D.o) = k :=
      Subtype.ext (by simp)
    rwa [he]

end Device

end Kin

end Katznelson.Hull
end
