module
public import Revision.UMFixed
public import Revision.ULLayer

/-! The attainable layers form a subgroup of the direct product rather than only a twisted relation. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Cocycle
open Stability Curves
variable {K : Type} [MetricSpace K] [Group K] {Z : Process}
  (α : Cocycle Z K) (A : Register)
variable {G D : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] [Group D]
  {T : G} {φ : D →* G} (C : Corner T Z φ)
variable [CompactSpace K] [IsTopologicalGroup K]


variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [ProperSpace E] (ρ : Model K E)
include ρ

theorem matrix_product (x y : C.Point) :
    α.layer A C x * α.layer A C y ⊆ α.layer A C (x*y) := by
  rintro _ ⟨a,ha,b,hb,rfl⟩
  have hk := unitary_nss ρ.rep ρ.cont ρ.faith ρ.unitary
  exact α.ordinary A C hk ha hb (matrix_fixed _ ρ (C.filter_le x)
    (α.fixed_subgroup A C hk x).2 (α.in_L A C hk hb))

theorem matrix_inverse {x : C.Point} {a : Array A K} (ha : a ∈ α.layer A C x) :
    a⁻¹ ∈ α.layer A C x⁻¹ := by
  obtain ⟨b,hb⟩ := α.layer_live A C x⁻¹
  have hm : b*a ∈ α.layer A C (x⁻¹*x) :=
    α.matrix_product A C ρ x⁻¹ x ⟨_,hb,_,ha,rfl⟩
  rw [inv_mul_cancel] at hm
  apply ((α.coset A C _ hb _).1).mpr
  rw [← mul_inv_rev]
  exact (α.H A C).inv_mem hm

def graph (ρ : Model K E) : Subgroup (C.Point × Array A K) where
  carrier := {x | x.2 ∈ α.layer A C x.1}
  one_mem' := (α.H A C).one_mem
  mul_mem' := fun {_ _} ha hb => α.matrix_product A C ρ _ _ ⟨_,ha,_,hb,rfl⟩
  inv_mem' := fun ha => α.matrix_inverse A C ρ ha
end Cocycle

end RegisterAction

end Katznelson.Lifting
end
