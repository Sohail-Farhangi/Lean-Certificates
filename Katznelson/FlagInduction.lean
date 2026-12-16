module
public import Katznelson.GridExtend
public import Katznelson.LayerTower

@[expose] public section
noncomputable section
namespace Katznelson.Flag
open Function Multiplicative NilBohr NilBohr.NilSystems.Components NilBohr.Malcev

namespace Layer

open NilBohr.Alweiss
variable {G K : Type} [Group G] [Group K] [TopologicalSpace G] [TopologicalSpace K]
    {Λ : Subgroup G} {Γ : Subgroup K} {a : Actions (Option Λ) Λ}
    (L : Layer a Γ) (u : G) (m : ℕ)

variable [IsTopologicalGroup G] [CompactSpace (G ⧸ Λ)] [T2Space (G ⧸ Λ)]
  [IsTopologicalGroup K] [T2Space K] [LocallyCompactSpace K] [ConnectedSpace K]
  [Group.IsNilpotent K] [DiscreteTopology Γ] [CompactSpace (K ⧸ Γ)]

theorem induction (R : LocalRoots K) (hi : Injective (fun x : K => x*x))
    (h : L.Topped u m) (r : ℕ) (hr : Hirsch.Bound Γ r) :
    ∃ (n : ℕ) (_ : GridChart Γ n) (T : (G ⧸ Λ) ≃ₜ (G ⧸ Λ)),
      (∀ x : G, T x = (↑(u * a.A none x) : G ⧸ Λ)) ∧ CircleTower (m+n) _ T := by
  induction r generalizing K m with
  | zero =>
    have : Finite Γ := hr
    let : CompactSpace K := compact_finite Γ
    have : Subsingleton K := compact_trivial R hi
    exact ⟨0,point Γ,L.finish u m h⟩
  | succ r ih =>
    rcases finite_or_infinite Γ with hfin|hinf
    · let : CompactSpace K := compact_finite Γ
      have : Subsingleton K := compact_trivial R hi
      exact ⟨0,point Γ,L.finish u m h⟩
    obtain ⟨p,hp,q,hq,he,ha⟩ := L.b.invariant
    obtain ⟨σ,hc,hs,_,_,_,⟨S⟩,⟨e⟩,hl⟩ := adapted Γ p hp q hq he R
    let : DiscreteTopology (Γ.subgroupOf q.ker) := discrete_restriction _ _
    have hi' : Injective (fun x : q.ker => x*x) := fun x y h =>
      Subtype.ext (hi (congrArg Subtype.val h))
    have hh := L.extend u m h ha σ hc hs hl
    obtain ⟨n,d,T,hT,hcT⟩ := ih (L.reduce ha) (m+1) S hi' hh ((hr p hp).congr e)
    refine ⟨n+1,d.extend hq hc hs hl (fun x hx => ⟨_,he ⟨x,hx⟩⟩),T,hT,?_⟩
    rwa [show m+(n+1) = (m+1)+n by omega]

end Layer

end Katznelson.Flag
end
