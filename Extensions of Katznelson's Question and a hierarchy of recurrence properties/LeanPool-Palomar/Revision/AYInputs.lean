module
public import Revision.AYCycles
public import Revision.JResults

/-! The host class of Proposition 21.1 and the explicit boundary to polynomial characteristic-factor theory. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight
namespace Positive
open Drive Joining

def Host (Z : Process) :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : MetrizableSpace Y)
    (_ : MeasurableSpace Y) (_ : BorelSpace Y) (T : System Y) (μ : ProbabilityMeasure Y)
    (he : T.ErgodicLaw μ), T.Minimal ∧ Distal T ∧ measured he.1 = Z

def Structural :=
  ∀ Z : Process, Host Z → ∀ J : Law Z, Moments J → J.plane.ergodic →
    ∃ K : Signal Z → Prop, Characteristic K ∧ Realized J K

theorem provision {V : Times} (hv : Windows V) (s : Structural) : Placement Host V := by
  apply average_on hv
  intro Z hz
  obtain ⟨Y,τ,_,_,_,_,T,μ,he,ht,hd,rfl⟩ := hz
  obtain ⟨J,h⟩ := realize (measured he.1)
  obtain ⟨_,hc,hk⟩ := s (measured he.1) ⟨Y,τ,‹_›,‹_›,‹_›,‹_›,T,μ,he,ht,hd,rfl⟩
    J h (J.joint h (pair_ergodic he))
  exact control hv h hc hk
end Positive

end Katznelson.Lifting.Averaging
end
