module

public import NilBohr.HKMMotions

/-!
# Control of displacement in a Lie tower

Compactness makes small motions uniformly close to the identity and
allows a neighborhood of the diagonal upstairs to be pushed through
a factor, provided it already contains the fibers.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Topology

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y]
    {T : X ≃ₜ X} {R : Y ≃ₜ Y} {d : ℕ}

/-- Small motions have their graphs in a given neighborhood of the diagonal. -/
theorem control [T2Space X] (H : FiniteOrder T d)
    (U : Set (X × X)) (hu : IsOpen U) (hd : ∀ x, (x,x) ∈ U) :
    ∃ W ∈ 𝓝 (1 : Motions H), ∀ g ∈ W, ∀ x, (x,g x) ∈ U := by
  let j := fun p : Motions H × X => (p.2,p.1 p.2)
  have hj : Continuous j := continuous_snd.prodMk Motions.eval_cont
  have hs : {(1 : Motions H)} ×ˢ univ ⊆ j ⁻¹' U := by
    rintro ⟨g,x⟩ ⟨(he : g = 1),_⟩
    subst g
    exact hd x
  obtain ⟨W,V,hW,_,hw,hv,h⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (hu.preimage hj) hs
  exact ⟨W,hW.mem_nhds (hw rfl),fun g hg x =>
    h (show (g,x) ∈ W ×ˢ V from ⟨hg,hv trivial⟩)⟩

/-- Push a displacement constraint through a compact factor map. -/
theorem push_control [T2Space Y] {π : X → Y} (hf : FactorMap T R π)
    (U : Set (X × X)) (hu : IsOpen U) (hs : ∀ x y, π x = π y → (x,y) ∈ U) :
    ∃ V : Set (Y × Y), IsOpen V ∧ (∀ y, (y,y) ∈ V) ∧
      ∀ x y, (π x,π y) ∈ V → (x,y) ∈ U := by
  have hj : Continuous (Prod.map π π) := hf.cont.prodMap hf.cont
  refine ⟨_, (hj.isClosedMap _ hu.isClosed_compl).isOpen_compl, ?_, ?_⟩
  · rintro y ⟨⟨x,z⟩,hbad,he⟩
    have he' : (π x,π z) = (y,y) := he
    exact hbad (hs x z ((congrArg Prod.fst he').trans (congrArg Prod.snd he').symm))
  · intro x y h
    by_contra hn
    exact h ⟨(x,y),hn,rfl⟩

end NilBohr.HKM
