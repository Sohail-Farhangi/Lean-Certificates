module
public import Revision.UResults

/-! Inverse lifts in a closed semigroup relation over a group of labels. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function



variable {G K : Type} [Group G] [Group K] [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [IsTopologicalGroup K] {R : G → K → Prop}

theorem reverse_link (hc : ∀ g, IsClosed {p | R g p})
    (hm : ∀ a b p q, R a p → R b q → R (a*b) (p*q))
    {g : G} {p q : K} (hp : R g p) (hq : R g⁻¹ q) : R g⁻¹ p⁻¹ := by
  let C := {r | R g⁻¹ r}
  let D := (fun r => r*p) '' C
  have hh : ∀ x ∈ D, ∀ y ∈ D, x*y ∈ D := by
    rintro _ ⟨r,hr,rfl⟩ _ ⟨s,hs,rfl⟩
    refine ⟨r*p*s,?_,mul_assoc _ _ _⟩
    have he := hm _ _ _ _ (hm _ _ _ _ (show R g⁻¹ r from hr) hp) (show R g⁻¹ s from hs)
    simpa only [inv_mul_cancel,one_mul,C,Set.mem_ofPred_eq] using he
  obtain ⟨_,⟨r,hr,rfl⟩,he⟩ := exists_idempotent_in_compact_subsemigroup
    continuous_mul_const D ⟨_,q,hq,rfl⟩ ((hc _).isCompact.image (continuous_mul_const p)) hh
  have h : r*p = 1 := mul_left_cancel (he.trans (mul_one _).symm)
  rw [← eq_inv_of_mul_eq_one_left h]
  exact hr

end Katznelson.Hull
end
