module
public import Revision.UH

/-! Both coset descriptions and the nonconstant conjugacy of (16.4). -/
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
variable [CompactSpace K] [T2Space K] [IsTopologicalGroup K]
theorem layer_right (x : C.Point) :
    α.layer A C x * turn A x.p (α.layer A C 1) ⊆ α.layer A C x := by
  simpa only [mul_one] using α.layer_mul A C x 1

theorem turn_prod (x y z : C.Point) :
    turn A x.p (α.layer A C y) * turn A (x*y).p (α.layer A C z) ⊆
      turn A x.p (α.layer A C (y*z)) := by
  rw [Corner.prod_p,turn_add A (C.filter_le x) (C.filter_le y),← turn_mul]
  exact turn_sub A _ (α.layer_mul A C y z)

theorem revert_right (x : C.Point) :
    turn A x.p (α.layer A C x⁻¹) * α.layer A C 1 ⊆ turn A x.p (α.layer A C x⁻¹) := by
  have h := α.turn_prod A C x x⁻¹ 1
  rw [mul_inv_cancel,Corner.one_p,α.layer_idem,mul_one] at h
  exact h

variable [SecondCountableTopology K]

theorem inverse_in {x : C.Point} {b : Array A K} (hb : b ∈ α.layer A C x) :
    b⁻¹ ∈ turn A x.p (α.layer A C x⁻¹) := by
  obtain ⟨c,hc⟩ := turn_nonempty A x.p (α.layer_live A C x⁻¹)
  have he := α.layer_mul A C x x⁻¹
  rw [mul_inv_cancel] at he
  have hh : b*c ∈ α.H A C := he ⟨b,hb,c,hc,rfl⟩
  have h := α.revert_right A C x
    (show c*(b*c)⁻¹ ∈ _ from ⟨c,hc,_,(α.H A C).inv_mem hh,rfl⟩)
  simpa only [mul_inv_rev,← mul_assoc,mul_inv_cancel,one_mul] using h

theorem coset (x : C.Point) {b : Array A K} (hb : b ∈ α.layer A C x)
    (y : Array A K) :
    (y ∈ α.layer A C x ↔ y*b⁻¹ ∈ α.H A C) ∧
    (y ∈ α.layer A C x ↔ b⁻¹*y ∈ turn A x.p (α.layer A C 1)) := by
  have hi := α.inverse_in A C hb
  constructor
  · constructor
    · intro hy
      have he := α.layer_mul A C x x⁻¹
      rw [mul_inv_cancel] at he
      exact he ⟨y,hy,_,hi,rfl⟩
    intro hy
    exact α.layer_left A C x ⟨_,hy,b,hb,inv_mul_cancel_right _ _⟩
  constructor
  · intro hy
    have he := α.turn_prod A C x x⁻¹ x
    rw [mul_inv_cancel,Corner.one_p,α.layer_idem,inv_mul_cancel] at he
    exact he ⟨_,hi,y,hy,rfl⟩
  intro hy
  exact α.layer_right A C x ⟨b,hb,_,hy,mul_inv_cancel_left _ _⟩

theorem conjugate (x : C.Point) {b : Array A K} (hb : b ∈ α.layer A C x)
    (y : Array A K) :
    y ∈ turn A x.p (α.layer A C 1) ↔ b*y*b⁻¹ ∈ α.H A C := by
  have hh := α.coset A C x hb (b*y)
  rw [← hh.1,hh.2,inv_mul_cancel_left]


end Cocycle

end RegisterAction

end Katznelson.Lifting
end
