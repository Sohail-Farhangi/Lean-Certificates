module
public import Revision.Hausdorff

/-! Closure of a cyclic subgroup using separate continuity only. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function


variable {G : Type} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

theorem subSemi (A : Subgroup G) : SeparatelyContinuousMul A where
  continuous_const_mul {a} := ((continuous_const_mul a.val).comp continuous_subtype_val).subtype_mk _
  continuous_mul_const {a} := ((continuous_mul_const a.val).comp continuous_subtype_val).subtype_mk _

omit [SeparatelyContinuousMul G] in
theorem subInv [ContinuousInv G] (A : Subgroup G) : ContinuousInv A where
  continuous_inv := (continuous_inv.comp continuous_subtype_val).subtype_mk _

variable [ContinuousInv G]
def circle (a : G) : Subgroup G where
  carrier := closure (Set.range fun n : ℤ => a^n)
  one_mem' := subset_closure ⟨0,zpow_zero _⟩
  mul_mem' {x y} hx hy := by
    rw [← closure_closure]
    refine MapsTo.closure (f := (· * y)) (fun u hu => ?_) (continuous_mul_const y) hx
    obtain ⟨n,rfl⟩ := hu
    refine MapsTo.closure (f := (a^n * ·)) (fun v hv => ?_) (continuous_const_mul _) hy
    obtain ⟨m,rfl⟩ := hv
    exact ⟨n+m,zpow_add _ _ _⟩
  inv_mem' {x} hx := by
    refine MapsTo.closure (f := Inv.inv) (fun u hu => ?_) continuous_inv hx
    obtain ⟨n,rfl⟩ := hu
    exact ⟨-n,zpow_neg _ _⟩

def point (a : G) : circle a := ⟨a,subset_closure ⟨1,zpow_one a⟩⟩

theorem dense_point (a : G) : DenseRange (fun n : ℤ => (point a)^n) := by
  intro x
  rw [mem_closure_iff]
  intro U hu hx
  obtain ⟨V,hv,rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨_,hm,⟨n,rfl⟩⟩ := mem_closure_iff.mp x.property V hv hx
  refine ⟨_,?_,Set.mem_range_self n⟩
  rw [Set.mem_preimage,Subgroup.coe_zpow]
  exact hm

end Katznelson.Hull
end
