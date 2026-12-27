module
public import Revision.ZMJAff
public import Revision.ZMPErg

/-! The affine path action satisfies all hypotheses of the capture argument. -/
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
variable {Z : Process} {J : Law Z}
namespace Stable
variable (h : Stable J)
def motion (he : J.plane.ergodic) : Drift (B.state J.plane.μ) where
  a := h.aff
  zero := by
    have h0 := h.aff_plane 0
    simp only [Prod.fst_zero,Prod.snd_zero,map_zero] at h0
    rw [h0]
    exact AlgEquiv.ext (fun x => on_zero x)
  mul := h.aff_mul
  preserves u t x := by
    exact B.pull_int (μ := (J.ξ : Measure (Joining.Path Z)))
      (ν := (J.ξ : Measure (Joining.Path Z))) (h u t) x
  erg x hx := rigid_scalar he x (fun a => (congrArg (fun g : Sym (B J.plane.μ) => g x)
    (h.aff_plane a).symm).trans (hx a.1 a.2))
theorem matches_plane (he : J.plane.ergodic) : Compatible J.plane (h.motion he) :=
  h.aff_plane
end Stable
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
