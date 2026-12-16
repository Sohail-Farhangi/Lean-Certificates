module
public import Katznelson.LayerStep
public import Katznelson.Fiber
public import Mathlib.Topology.Algebra.ProperAction.Basic

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems.Components

namespace Layer

open NilBohr.Alweiss
variable {G K : Type} [Group G] [Group K] [TopologicalSpace G] [TopologicalSpace K]
    {Λ : Subgroup G} {Γ : Subgroup K} {a : Actions (Option Λ) Λ}
    (L : Layer a Γ) (u : G) (m : ℕ)

def Topped : Prop :=
  ∃ T : (G ⧸ L.group) ≃ₜ (G ⧸ L.group),
    (∀ x : G, T x = (↑(u * a.A none x) : G ⧸ L.group)) ∧ CircleTower m _ T

variable [IsTopologicalGroup G] [CompactSpace (G ⧸ Λ)] [T2Space (G ⧸ Λ)]

theorem extend [CompactSpace (K ⧸ Γ)] (h : L.Topped u m)
    {q : K →* Multiplicative ℝ} (hq : ∀ i x, q (L.b.A i x) = q x)
    [CompactSpace (q.ker ⧸ Γ.subgroupOf q.ker)]
    (σ : Multiplicative ℝ →* K) (hc : Continuous σ) (hs : ∀ t, q (σ t) = t)
    (hl : σ (ofAdd 1) ∈ Γ) : (L.reduce hq).Topped u (m+1) := by
  have : CompactSpace (G ⧸ L.group) := compact_factor _ L.contains
  have : IsClosed (L.group : Set G) := L.closed
  have : CompactSpace (G ⧸ (L.reduce hq).group) := compact_factor _ (L.reduce hq).contains
  have : IsClosed ((L.reduce hq).group : Set G) := (L.reduce hq).closed
  obtain ⟨T,hT⟩ := affine_exists a.dies none (a.cont none) (L.reduce hq).stable u
  obtain ⟨S,hS,hcS⟩ := h
  refine ⟨T,hT,.step ?_ hcS⟩
  exact circle_step (L.reduce_le hq) (L.e.comp σ) (L.cont.comp hc)
    ((L.reduce hq).contains (L.lattice _ hl)) (fun t => L.reduce_normal hq (σ t))
    (fun t => L.compatible hq (σ t)) (L.traverses hq hs) hT hS

omit [IsTopologicalGroup G] [CompactSpace (G ⧸ Λ)] [T2Space (G ⧸ Λ)] in
theorem finish [Subsingleton K] (h : L.Topped u m) :
    ∃ T : (G ⧸ Λ) ≃ₜ (G ⧸ Λ),
      (∀ x : G, T x = (↑(u * a.A none x) : G ⧸ Λ)) ∧ CircleTower m _ T := by
  have he : L.group = Λ := le_antisymm (by
    rintro _ ⟨x,t,ht,rfl⟩
    simpa only [Subsingleton.elim x 1,map_one,one_mul] using ht) L.contains
  unfold Topped at h
  rwa [he] at h

end Layer

end Katznelson.Flag
end
