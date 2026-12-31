module

public import PMix.SectorOrbit
public import Mathlib.Data.Set.Finite.Lemmas

/-! # Many distinct choices while leaving the first coordinate fixed -/
@[expose] public section
namespace PMix.Sectors
open Set
variable {X Γ : Type*} {U V O : Set X} {patches : Set (Set X)} {g : Γ → X → X} {z w : X}

def Copies (g : Γ → X → X) (x y : X) (N : ℕ) :=
  ∃ i : Fin N → Γ, (∀ j, g (i j) x = x) ∧ Function.Injective (fun j ↦ g (i j) y)

def Mobile (g : Γ → X → X) (x y : X) := ∀ N, Copies g x y N

theorem Region.mobile (h : Region patches O) (hs : Seed patches U V z w)
    (hm : Moves g) (hl : ∀ T ∈ patches, Localized g T) (ho : O.Infinite)
    {x y : X} (hy : y ∈ O) (hne : x ≠ y) : Mobile g x y := by
  intro N
  let T := O \ {x}
  have ht : T.Infinite := ho.sdiff (Set.finite_singleton _)
  have : Infinite T := ht.to_subtype
  let b : Fin N ↪ T := Fin.valEmbedding.trans (Infinite.natEmbedding T)
  have hit (j : Fin N) : PairLink g x y x (b j).val :=
    h.reaches hs hm hl hy (b j).property.1 hne (Ne.symm (b j).property.2)
  unfold PairLink at hit
  choose i hi hi' using hit
  refine ⟨i,hi,?_⟩
  intro j k hh
  apply b.injective
  apply Subtype.ext
  exact (hi' j).symm.trans (hh.trans (hi' k))

end PMix.Sectors
