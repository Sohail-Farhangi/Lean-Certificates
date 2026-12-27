module
public import Revision.ZMJROffset
public import Revision.YQTower

/-! Coordinate ports, and simultaneous capture of all labels up to a given degree. -/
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
def path_port (h : Moments J) (st : Stable J) (he : J.plane.ergodic) (p : Poly) :
    Port ((st.motion he).group 0 p) Z where
  π z := z p
  mp := J.coord p
  moves := by
    rintro _ ⟨u,t,ht,rfl⟩
    exact eval_shift h st p u t ht

theorem capture_path (h : Moments J) (st : Stable J) (he : J.plane.ergodic)
    (hv : Windows V) (ht : BasedTower Z) (d : ℕ) :
    ∃ Y : Base (B.state J.plane.μ),
      (∀ x ∈ Y.S, Shields (B.state J.plane.μ) (tests J.plane V) x) ∧
      ∀ p : Poly, p.natDegree ≤ d+1 → ∀ x, B.pull (J.coord p) x ∈ Y.S := by
  obtain ⟨Y,hr,hy,hc⟩ := capture (st.matches_plane he) d he hv
  refine ⟨Y,hy,fun p hp => ?_⟩
  have hs : Saturated Y ((st.motion he).group 0 p) :=
    ⟨(st.motion he).ergodic _ _,fun _ hg =>
      (hr _ (Drift.restrict (Nat.zero_le d) hp hg)).eqv,hc p hp⟩
  exact Port.tower hs ht (path_port h st he p)
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end
