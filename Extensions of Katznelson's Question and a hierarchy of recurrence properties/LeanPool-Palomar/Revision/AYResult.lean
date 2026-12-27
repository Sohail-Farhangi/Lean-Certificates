module
public import Revision.AYTransfer
public import Revision.AYInputs

/-! Final jointly intersective assertion of §21.5 with the precise external structure and positivity inputs visible. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight
namespace Positive
open Drive Hull
variable {X : Set ZeroCase.Ω}

theorem sufficient (C : ZeroCase.Record X) (hm : Placement Host (returns C))
    (hb : ∀ Z, Host Z → RecurrenceInput Z) {F : List Poly} (hf : JointRoot F) :
    Works C.S F := by
  intro Y τ hc hy T ht hd U ho hn L
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have : Nonempty Y := hn.to_subtype.map Subtype.val
  obtain ⟨μ,he⟩ := T.ergodic_exists
  have hp : Host (measured he.1) :=
    ⟨Y,τ,hc,hy,‹_›,‹_›,T,μ,he,ht,hd,rfl⟩
  obtain ⟨t,hS,hL,_,hv⟩ := transfer C hm hp (hb _ hp) (positive_open ht he.1 ho hn) hf L
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hv.ne'
  exact ⟨t,hS,hL,x,hx⟩

theorem section21_5 (C : ZeroCase.Record X) (s : Structural)
    (hb : ∀ Z, Host Z → RecurrenceInput Z) (F : List Poly) :
    Works C.S F ↔ JointRoot F :=
  ⟨necessary,sufficient C (provision (windows C) s) hb⟩
end Positive

end Katznelson.Lifting.Averaging
end
