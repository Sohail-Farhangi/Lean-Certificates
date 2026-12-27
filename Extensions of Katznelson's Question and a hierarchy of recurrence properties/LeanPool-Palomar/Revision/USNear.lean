module
public import Revision.USGate

/-! Finite-window rigidity via one-coordinate normal quotients rather than geodesic centers. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Stability
variable {I K : Type} [TopologicalSpace K] [Group K] [CompactSpace K] [T2Space K]

theorem near_window {H : Subgroup (I → K)}
    (h : IsClosed (H : Set (I → K))) (hc : Diagonal H) (hK : NormalNSS K)
    {F : Set I} (hf : F.Finite) :
    ∃ W : Set (I → K), IsOpen W ∧ (H : Set (I → K)) ⊆ W ∧
      ∀ V : Subgroup (I → K), Diagonal V → (V : Set (I → K)) ⊆ W →
        ∀ x ∈ V, Projected F x H := by
  induction F, hf using Set.Finite.induction_on with
  | empty => exact ⟨Set.univ,isOpen_univ,Set.subset_univ _,
      fun _ _ _ _ _ => ⟨1,H.one_mem,by simp⟩⟩
  | @insert i F _ _ ih =>
    obtain ⟨W,ho,hw,he⟩ := ih
    obtain ⟨U,hu,hn,hl⟩ := hK _ (last_closed F i h) (normal_last F i hc)
    let O := {x : I → K | obey F i H x}ᶜ ∪ (fun x => x i) ⁻¹' U
    have hO : IsOpen O := (obey_closed F i h).isOpen_compl.union
      (hu.preimage (continuous_apply i))
    refine ⟨W ∩ O,ho.inter hO,fun x hx => ⟨hw hx,?_⟩,?_⟩
    · by_cases hx' : obey F i H x
      · exact Or.inr (hn ⟨x,hx,hx',rfl⟩)
      exact Or.inl hx'
    intro V hv hs x hx
    apply lift_last hv hc _ hx (he V hv (hs.trans Set.inter_subset_left) x hx)
    apply hl
    rintro _ ⟨z,hz,hz',rfl⟩
    exact (hs hz).2.resolve_left (fun nh => nh hz')

theorem near_limit {p : Ultra} {H : Subgroup (I → K)}
    {V : ℤ → Subgroup (I → K)} (h : IsClosed (H : Set (I → K)))
    (hc : Diagonal H) (hK : NormalNSS K) (hv : ∀ t, Diagonal (V t))
    (hr : reach p (fun t => (V t : Set (I → K))) ⊆ H)
    {F : Set I} (hf : F.Finite) :
    ∀ᶠ t in baseF p, ∀ x ∈ V t, Projected F x H := by
  obtain ⟨W,ho,hw,he⟩ := near_window h hc hK hf
  filter_upwards [tight ho.isClosed_compl.isCompact
    (fun _ h' hh => h' (hw (hr hh)))] with t ht
  exact he (V t) (hv t) (fun x hx => by by_contra hh; exact ht x hh hx)


end Stability

end RegisterAction

end Katznelson.Lifting
end
