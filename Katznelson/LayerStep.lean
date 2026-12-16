module
public import Katznelson.FlagLayers

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems.Components

namespace Layer

variable {G K : Type} [Group G] [Group K] [TopologicalSpace G] [TopologicalSpace K]
    {Λ : Subgroup G} {Γ : Subgroup K} {a : Actions (Option Λ) Λ}
    (L : Layer a Γ)
    {q : K →* Multiplicative ℝ} (hq : ∀ i x, q (L.b.A i x) = q x)

def reduce : Layer a (Γ.subgroupOf q.ker) where
  e := L.e.comp q.ker.subtype
  cont := L.cont.comp continuous_subtype_val
  lattice := fun x hx => L.lattice x.val hx
  b := L.b.onKernel hq
  transport := fun x => L.transport x.val
  conjugate := fun t x => L.conjugate t x.val

theorem reduce_le : (L.reduce hq).group ≤ L.group := by
  rintro _ ⟨x,t,ht,rfl⟩
  exact ⟨x.val,t,ht,rfl⟩

theorem reduce_mem (x : K) (t : G) (hx : q x = 1) (ht : t ∈ Λ) :
    L.e x * t ∈ (L.reduce hq).group :=
  ⟨⟨x,hx⟩, t,ht,rfl⟩

theorem single_mem {x : K} (hx : q x = 1) : L.e x ∈ (L.reduce hq).group :=
  by simpa only [mul_one] using L.reduce_mem hq x 1 hx Λ.one_mem

theorem reduce_normal (y : K) (g : G) (hg : g ∈ (L.reduce hq).group) :
    (L.e y)⁻¹ * g * L.e y ∈ (L.reduce hq).group := by
  obtain ⟨x,t,ht,rfl⟩ := hg
  have he : (L.e y)⁻¹ * (L.e x.val * t) * L.e y = L.e (y⁻¹*x.val*L.b.A (some ⟨t,ht⟩) y) * t := by
    rw [map_mul,map_mul,map_inv,L.conjugate]
    change _ = ((L.e y)⁻¹ * L.e x.val * (t * L.e y * t⁻¹)) * t
    group
  rw [show (L.reduce hq).e x = L.e x.val by rfl,he]
  exact L.reduce_mem hq _ _ (by rw [map_mul,map_mul,map_inv,hq,
    show q x.val = 1 from x.property]; simp) ht

theorem compatible (x : K) : (L.e x)⁻¹ * a.A none (L.e x) ∈ (L.reduce hq).group := by
  rw [← L.transport,← map_inv,← map_mul]
  exact L.single_mem hq (by rw [map_mul,map_inv,hq,inv_mul_cancel])

theorem traverses {σ : Multiplicative ℝ →* K} (hs : ∀ t, q (σ t) = t)
    (g : G) (hg : g ∈ L.group) : ∃ t, (L.e (σ t))⁻¹ * g ∈ (L.reduce hq).group := by
  obtain ⟨x,t,ht,rfl⟩ := hg
  refine ⟨q x,?_⟩
  rw [← mul_assoc,← map_inv,← map_mul]
  exact L.reduce_mem hq _ _ (by rw [map_mul,map_inv,hs,inv_mul_cancel]) ht

end Layer

end Katznelson.Flag
end
