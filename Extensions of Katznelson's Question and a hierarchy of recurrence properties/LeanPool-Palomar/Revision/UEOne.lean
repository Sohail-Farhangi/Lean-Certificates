module
public import Revision.UPGrow
public import Revision.UH

/-! The identity configuration via topological polynomial IP recurrence on the row lattice. -/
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
variable [CompactSpace K] [T2Space K] [IsTopologicalGroup K] [SecondCountableTopology K]

theorem attains_one : 1 ∈ α.Attain A C.e := by
  obtain ⟨Y,hy,⟨x,hx⟩,hm⟩ := PET.choose_minimal (α.exists_config A C.one)
    (α.attainable_closed A C.e) (α.steady A _)
  have hx' := PET.hits C.one.2.1 C.idem hm hy hx
  have hxH : x ∈ α.H A C := hx'
  have hinv : x⁻¹ ∈ turn A C.e (α.Attain A C.e) := (α.H A C).inv_mem hxH
  have he := α.fundamental A C.one.2.1 C.one.2.1
    (show x*x⁻¹ ∈ _ from ⟨x,hy hx,x⁻¹,hinv,rfl⟩)
  rwa [C.idem,mul_inv_cancel] at he

theorem layer_le (x : C.Point) : α.layer A C x ⊆ α.Attain A x.p := by
  intro y hy
  have h := α.fundamental A C.one.2.1 (C.filter_le x)
    (show (1:Array A K)*y ∈ _ from ⟨1,α.attains_one A C,y,hy,rfl⟩)
  rwa [x.unitL,one_mul] at h

end Cocycle

end RegisterAction

end Katznelson.Lifting
end
