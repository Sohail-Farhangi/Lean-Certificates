module
public import Revision.XKFactors

/-! A subgroup with Hausdorff quotient in a compact intermediate group is closed in the entire ambient group. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression

variable {G : Type} [Group G] [TopologicalSpace G]
    {K B : Subgroup G}

structure Clean (K B : Subgroup G) : Prop where
  le : B ≤ K
  normal : (B.subgroupOf K).Normal
  haus : T2Space (K ⧸ B.subgroupOf K)

theorem Clean.closed (h : Clean K B) [T2Space G] [CompactSpace K] :
    IsClosed (B : Set G) := by
  have := h.haus
  let q : K → K ⧸ B.subgroupOf K := QuotientGroup.mk
  have hc : IsClosed (q ⁻¹' {q 1}) := isClosed_singleton.preimage QuotientGroup.continuous_mk
  have he : (B : Set G) = (fun x : K => x.val) '' (q ⁻¹' {q 1}) := by
    ext x
    constructor
    · intro hx
      refine ⟨⟨x,h.le hx⟩,?_,rfl⟩
      change q ⟨x,h.le hx⟩ = q 1
      symm
      exact QuotientGroup.eq.mpr (by simpa using (show (⟨x,h.le hx⟩ : K) ∈ B.subgroupOf K from hx))
    rintro ⟨y,hy,rfl⟩
    change q y = q 1 at hy
    have hm := QuotientGroup.eq.mp hy.symm
    rw [inv_one,one_mul] at hm
    exact hm
  rw [he]
  exact (hc.isCompact.image continuous_subtype_val).isClosed

theorem Clean.learn (h : Clean K B) : ∀ x ∈ B, ∀ y ∈ K, bracket x y ∈ B := by
  intro x hx y hy
  let a : K := ⟨x,h.le hx⟩
  let b : K := ⟨y,hy⟩
  have hi : a⁻¹ ∈ B.subgroupOf K := (B.subgroupOf K).inv_mem (show a ∈ B.subgroupOf K from hx)
  have hd : a * (b*a⁻¹*b⁻¹) ∈ B.subgroupOf K :=
    (B.subgroupOf K).mul_mem hx (h.normal.conj_mem _ hi _)
  change x * (y*x⁻¹*y⁻¹) ∈ B at hd
  simpa only [bracket,mul_assoc] using hd


end Katznelson.RightGroup
end
