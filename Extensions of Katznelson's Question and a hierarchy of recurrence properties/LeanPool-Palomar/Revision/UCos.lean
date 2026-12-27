module
public import Revision.UFund
public import Revision.UTurn

/-! Projected configuration sets and their product law before taking cosets. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Cocycle
variable {K : Type} [TopologicalSpace K] [Group K] {Z : Process}
  (α : Cocycle Z K) (A : Register)

variable {G D : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] [Group D]
  {T : G} {φ : D →* G} (C : Corner T Z φ)

omit [ContinuousMul G] in
def layer (x : C.Point) : Set (Array A K) := turn A C.e (α.Attain A x.p)

omit [ContinuousMul G] in
theorem layer_closed (x : C.Point) : IsClosed (α.layer A C x) := turn_closed ..

variable [CompactSpace K] [T2Space K] [IsTopologicalGroup K]

omit [ContinuousMul G] [IsTopologicalGroup K] in
theorem act_layer (x y : C.Point) :
    turn A x.p (α.layer A C y) = turn A x.p (α.Attain A y.p) := by
  unfold layer
  rw [← turn_add A (C.filter_le x) C.one.2.1,x.unitR]

theorem layer_mul (x y : C.Point) :
    α.layer A C x * turn A x.p (α.layer A C y) ⊆ α.layer A C (x*y) := by
  have h := turn_sub A C.e (α.fundamental A (C.filter_le x) (C.filter_le y))
  rw [turn_mul,← turn_add A C.one.2.1 (C.filter_le x),x.unitL] at h
  rw [α.act_layer A C x y]
  exact h

omit [ContinuousMul G] [IsTopologicalGroup K] in
theorem layer_idem (x : C.Point) : turn A C.e (α.layer A C x) = α.layer A C x := by
  unfold layer
  rw [← turn_add A C.one.2.1 C.one.2.1,C.idem]

theorem layer_left (x : C.Point) :
    α.layer A C 1 * α.layer A C x ⊆ α.layer A C x := by
  have h := α.layer_mul A C 1 x
  rw [Corner.one_p,α.layer_idem,one_mul] at h
  exact h

variable [SecondCountableTopology K]
omit [ContinuousMul G] [T2Space K] in
theorem layer_live (x : C.Point) : (α.layer A C x).Nonempty :=
  turn_nonempty A _ (α.exists_config A x.live)


end Cocycle

end RegisterAction

end Katznelson.Lifting
end
