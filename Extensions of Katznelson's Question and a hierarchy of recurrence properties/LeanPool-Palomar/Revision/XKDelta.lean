module
public import Revision.XKPeel

/-! Group-valued differences in a normal subgroup of a possibly smaller normalizer. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression

variable {G : Type} [Group G]

def suitable (N : Subgroup G) (e : G →* G) : Subgroup G where
  carrier := {x | x ∈ Subgroup.normalizer N ∧ x * (e x)⁻¹ ∈ N}
  one_mem' := ⟨one_mem _,by simp⟩
  mul_mem' := by
    intro x y hx hy
    refine ⟨mul_mem hx.1 hy.1,?_⟩
    have hc := (Subgroup.mem_normalizer_iff.mp hx.1 _).mp hy.2
    convert N.mul_mem hc hx.2 using 1
    rw [map_mul]
    group
  inv_mem' := by
    intro x hx
    refine ⟨inv_mem hx.1,?_⟩
    have hc := (Subgroup.mem_normalizer_iff''.mp hx.1 _).mp (N.inv_mem hx.2)
    convert hc using 1
    rw [map_inv]
    group

theorem normal_test {H N : Subgroup G} (h : ∀ x ∈ H, ∀ y ∈ N, x*y*x⁻¹ ∈ N) :
    H ≤ Subgroup.normalizer N := by
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  intro y
  refine ⟨h _ hx y, fun hy => ?_⟩
  simpa [mul_assoc] using h _ (H.inv_mem hx) _ hy


end Katznelson.RightGroup
end
