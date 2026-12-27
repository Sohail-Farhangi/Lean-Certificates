module
public import Revision.UTransfer

/-! Attainability is invariant under constant left and right multiplication. -/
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

variable {p : Ultra} {x : Array A K}

theorem const_right (hx : x ∈ α.Attain A p) (k : K) :
    (fun a => x a * k) ∈ α.Attain A p := by
  have he : normalize A (fun a => x a * k) = normalize A x := by
    ext1 i
    simp [normalize,mul_assoc]
  intro B hb F hf U hu
  rw [he] at hu
  exact hx B hb F hf U hu

variable [IsTopologicalGroup K]

theorem const_left (hx : x ∈ α.Attain A p) (k : K) :
    (fun a => k*x a) ∈ α.Attain A p := by
  intro B hb F hf U hu
  have h : normalize A (fun a => k*x a) = twistBy A k (normalize A x) := by
    ext1 i
    simp [twistBy,normalize,mul_assoc]
  have e : twistBy A k (normalize A (normalize A x)) =
      normalize A (fun a => k*x a) := by
    rw [h]
    ext1 a
    simp [twistBy,normalize]
  rw [← e] at hu
  obtain ⟨H,W,V,hH,hw,hk,hv,hv',hh⟩ := α.transfer A hu hb hf
  obtain ⟨j,D,hd,he⟩ := α.rich _ _ hb hb W hw ⟨_,hk⟩
  exact (hx _ hd _ hH _ (hv.mem_nhds hv')).mono (hh D j (fun y hy => (he y hy).2))

end Cocycle

end RegisterAction

end Katznelson.Lifting
end
