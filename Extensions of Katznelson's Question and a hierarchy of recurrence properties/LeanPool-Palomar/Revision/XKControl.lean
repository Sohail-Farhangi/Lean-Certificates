module
public import Revision.XKClean

/-! Check a commutator condition modulo a previously collapsed kernel on generators. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression

variable {G : Type} [Group G] [TopologicalSpace G] {K B : Subgroup G}

theorem Clean.control (h : Clean K B) {a : G} (ha : a ∈ K) :
    ∃ D : Subgroup G, ∀ g ∈ K, g ∈ D ↔ bracket a g ∈ B := by
  have := h.normal
  let f := QuotientGroup.mk' (B.subgroupOf K)
  let M := (Subgroup.centralizer {f ⟨a,ha⟩}).comap f
  refine ⟨M.map K.subtype,fun g hg => ?_⟩
  have hm : g ∈ M.map K.subtype ↔ (⟨g,hg⟩ : K) ∈ M := by
    constructor
    · rintro ⟨x,hx,he⟩
      rwa [← (show x = (⟨g,hg⟩ : K) from Subtype.ext he)]
    exact fun hx => ⟨_,hx,rfl⟩
  rw [hm]
  change f ⟨g,hg⟩ ∈ Subgroup.centralizer {f ⟨a,ha⟩} ↔
    bracket (⟨a,ha⟩ : K) ⟨g,hg⟩ ∈ B.subgroupOf K
  have hb (x y : K) : bracket x y ∈ B.subgroupOf K ↔ f x * f y = f y * f x := by
    have hv : bracket x y ∈ f.ker ↔ f x * f y = f y * f x := by
      rw [MonoidHom.mem_ker,bracket,map_mul,map_mul,map_mul,map_inv,map_inv,mul_inv_eq_one,
        mul_inv_eq_iff_eq_mul]
    rwa [show f.ker = B.subgroupOf K from QuotientGroup.ker_mk' _] at hv
  rw [Subgroup.mem_centralizer_iff,Set.forall_mem_singleton,hb]


end Katznelson.RightGroup
end
