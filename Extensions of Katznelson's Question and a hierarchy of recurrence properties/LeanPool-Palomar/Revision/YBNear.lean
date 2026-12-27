module
public import Revision.YBIntegral
public import Revision.YBSelect

/-! The open-set assertion reduces to positive mass of the diagonal neighborhood in the ordinary path law. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Positive
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight Joining Hull Drive
variable {X : Set ZeroCase.Ω}
def Near (F : List Poly) : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {T : System Y} {μ : ProbabilityMeasure Y}
    (he : T.ErgodicLaw μ), T.Minimal → Distal T →
    ∀ J : Law (measured he.1), Moments J → ∀ U : Set Y, IsOpen U → U.Nonempty →
      0 < (J.ξ : Measure (Joining.Path (measured he.1))) (box (measured he.1) U (0::F))

theorem of_near (C : ZeroCase.Record X) {F : List Poly} (hf : Near F) : Works C.S F := by
  intro Y τ hc hy T ht hd U ho hn L
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have : Nonempty Y := hn.to_subtype.map Subtype.val
  obtain ⟨μ,he⟩ := T.ergodic_exists
  have hp : Host (measured he.1) := ⟨Y,τ,hc,hy,‹_›,‹_›,T,μ,he,ht,hd,rfl⟩
  obtain ⟨J,h⟩ := realize (measured he.1)
  have hu := positive_open ht he.1 ho hn
  have hh := hf he ht hd J h U ho hn
  obtain ⟨t,hS,hL,_,hv⟩ := send_positive (F:=F) C (proposition21_1 (windows C)) hp hu
    ⟨_,ENNReal.toReal_pos hh.ne' (measure_ne_top _ _),box_law hu h F⟩ L
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hv.ne'
  exact ⟨t,hS,hL,x,hx⟩

end Katznelson.Lifting.Averaging.Positive
end
