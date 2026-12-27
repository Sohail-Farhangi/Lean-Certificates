module
public import Revision.ZMJRCover
public import Revision.ZMJRFull
public import Revision.AJModel
public import Revision.ZMPAll

/-! Ergodic processes with based compact towers have detecting polynomial path laws. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
open Polynomial Degree Clock Joining
open Fibres
variable {Z : Process} {J : Law Z} {V : Times}
theorem resolves_path (h : Moments J) (st : Stable J) (he : J.plane.ergodic)
    (hv : Windows V) (ht : BasedTower Z) : Resolves V J.plane := by
  apply resolve_real
  intro x hx
  apply sub_eq_zero.mp
  let y := onAlg J.plane (b 1) x - x
  have hy : y ∈ tests J.plane V := ⟨x,hx,rfl⟩
  apply zero_by_tests (J:=J) y (test_zero J.plane V _ hy)
  rintro s ⟨hs,d,hd⟩
  obtain ⟨Y,ho,hw⟩ := capture_path h st he hv ht d
  exact (event_int (μ:=(J.ξ : Measure (Joining.Path Z))) y hs).symm.trans (ho _ (hd Y hw) y hy)

theorem controlled (hv : Windows V) (Z : Process)
    [TopologicalSpace Z.Y] [MetrizableSpace Z.Y] [CompactSpace Z.Y] [BorelSpace Z.Y]
    (he : Z.Ergodic) (ht : BasedTower Z) : Controls V Z := by
  obtain ⟨J,h,st⟩ := stable_law Z
  exact ⟨J,h,J.plane.detects (resolves_path h st (J.joint h he) hv ht)⟩
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
