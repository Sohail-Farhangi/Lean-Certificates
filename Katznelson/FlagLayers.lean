module
public import Katznelson.InvariantLine
public import Katznelson.Quotients

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems.Components

variable {G K : Type} [Group G] [Group K] [TopologicalSpace G] [TopologicalSpace K]
    {Λ : Subgroup G} {Γ : Subgroup K}

structure Layer (a : Actions (Option Λ) Λ) (Γ : Subgroup K) where
  e : K →* G
  cont : Continuous e
  lattice : ∀ x ∈ Γ, e x ∈ Λ
  b : Actions (Option Λ) Γ
  transport : ∀ x, e (b.A none x) = a.A none (e x)
  conjugate : ∀ (t : Λ) x, e (b.A (some t) x) = t.val * e x * t.val⁻¹

namespace Layer

variable {a : Actions (Option Λ) Λ} (L : Layer a Γ)

def group : Subgroup G where
  carrier := {g | ∃ x : K, ∃ t ∈ Λ, L.e x * t = g}
  one_mem' := ⟨1,1,Λ.one_mem,by simp⟩
  mul_mem' := by
    rintro _ _ ⟨x,t,ht,rfl⟩ ⟨y,s,hs,rfl⟩
    refine ⟨x * L.b.A (some ⟨t,ht⟩) y,t*s,Λ.mul_mem ht hs,?_⟩
    rw [map_mul,L.conjugate]
    change L.e x * (t * L.e y * t⁻¹) * (t*s) = _
    group
  inv_mem' := by
    rintro _ ⟨x,t,ht,rfl⟩
    refine ⟨L.b.A (some ⟨t⁻¹,Λ.inv_mem ht⟩) x⁻¹,t⁻¹,Λ.inv_mem ht,?_⟩
    rw [L.conjugate,map_inv]
    change t⁻¹ * (L.e x)⁻¹ * (t⁻¹)⁻¹ * t⁻¹ = _
    group

theorem contains : Λ ≤ L.group := fun _ hx => ⟨1,_,hx,by simp⟩

theorem stable (g : G) (h : g ∈ L.group) : a.A none g ∈ L.group := by
  obtain ⟨x,t,ht,rfl⟩ := h
  exact ⟨L.b.A none x,_,a.preserves none t ht,by rw [L.transport,map_mul]⟩

theorem closed [CompactSpace (K ⧸ Γ)] [T2Space (G ⧸ Λ)] : IsClosed (L.group : Set G) := by
  have h (x y : K) (hh : x⁻¹*y ∈ Γ) : (L.e x)⁻¹ * L.e y ∈ Λ := by
    simpa only [map_mul,map_inv] using L.lattice _ hh
  have he : (L.group : Set G) = (QuotientGroup.mk : G → G ⧸ Λ) ⁻¹'
      Set.range (cosets L.e h) := by
    ext g
    constructor
    · rintro ⟨x,t,ht,rfl⟩
      exact ⟨(x : K ⧸ Γ),QuotientGroup.eq.mpr (by simpa using ht :
        (L.e x)⁻¹ * (L.e x * t) ∈ Λ)⟩
    rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective y
    rw [cosets_mk,QuotientGroup.eq] at hy
    exact ⟨x,_,hy,mul_inv_cancel_left _ _⟩
  rw [he]
  exact (isCompact_range (cosets_cont L.e h L.cont)).isClosed.preimage QuotientGroup.continuous_mk

end Layer

end Katznelson.Flag
end
