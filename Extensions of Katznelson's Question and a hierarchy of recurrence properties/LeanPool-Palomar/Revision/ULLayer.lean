module
public import Revision.ULHold

/-! From convergence of classes to the ordinary product rule and the finite-group case. -/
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

open Stability

theorem in_L (hk : NormalNSS K) {x : C.Point} {b : Array A K} (hb : b ∈ α.layer A C x) :
    b ∈ L (α.seed A C) := by
  have he := (α.fixed_subgroup A C hk x).1
  have norm (y : Array A K) : y ∈ α.H A C ↔ b*y*b⁻¹ ∈ α.H A C := by
    have h := α.conjugate A C x hb y
    rw [he] at h
    exact h
  refine ⟨fun y hy => (norm y).mp hy,fun y hy => ?_,fun a => ?_⟩
  · apply (norm _).mpr
    rw [inv_inv,← mul_assoc,← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right]
    exact hy
  exact ((α.coset A C x hb _).1).mp
    (steady_turn A C.e (α.steady A x.p) _ _ hb)

theorem ordinary {x y : C.Point} (hk : NormalNSS K)
    {a b : Array A K} (ha : a ∈ α.layer A C x) (hb : b ∈ α.layer A C y)
    (h : Fixes (α.seed A C) x.p b) : a*b ∈ α.layer A C (x*y) := by
  refine α.layer_mul A C x y ⟨a,ha,b,?_,rfl⟩
  intro U hu
  filter_upwards [h U hu,(α.fixed_subgroup A C hk x).2] with t ⟨z,hz,he⟩ ht
  let f := A.changeRows t
  have hh : (z ∘ f.symm) * b⁻¹ ∈ (α.seed A C).H := by
    apply (ht _).mpr
    have hh : (z ∘ f.symm * b⁻¹) ∘ f = z*(twist A t b)⁻¹ := by
      ext1; simp [twist,f]; rfl
    rw [show A.changeRows t = f from rfl,hh]
    exact he
  exact ⟨z,⟨_,((α.coset A C y hb _).1).mpr hh,show (z ∘ f.symm) ∘ f = z by
    ext1; simp⟩,hz⟩

theorem finite_product [Finite K] (x y : C.Point) :
    α.layer A C x * α.layer A C y ⊆ α.layer A C (x*y) := by
  rintro _ ⟨a,ha,b,hb,rfl⟩
  exact α.ordinary A C (finite_nss K) ha hb (fix_of_event _
    (finite_fixed _ (C.filter_le x) (α.fixed_subgroup A C (finite_nss K) x).2
      (α.in_L A C (finite_nss K) hb)))

end Cocycle

end RegisterAction

end Katznelson.Lifting
end
