module

public import PMix.Carries
public import PMix.MaximumMinor

/-! # A finite list of words expanding all normalized simple wedges -/
@[expose] public section
noncomputable section
open Matrix Set
open scoped Matrix Classical
namespace PMix.Wedge

variable {k : ℕ} {ι η : Type*} {A : ι → Square k}

def boosts (M : Square k) : Set (Row k × Row k) :=
  {z | ∃ a b, 2 * size M < |cross (z.1 ᵥ* M) (z.2 ᵥ* M) a b|}

def Boosts (A : ι → Square k) : Prop :=
  ∀ z ∈ pairs k, ∃ l, z ∈ boosts (multiply A l)

theorem boosts_open (M : Square k) : IsOpen (boosts M) := by
  simp only [boosts,ofPred_exists]
  apply isOpen_iUnion
  intro a
  apply isOpen_iUnion
  intro b
  apply isOpen_lt continuous_const
  simp only [cross,vecMul,dotProduct]
  fun_prop

theorem Boosts.finite (h : Boosts A) :
    ∃ F : Finset ι, ∀ {η : Type} {D : η → Square k}, Carries A F D → Boosts D := by
  have hc : pairs k ⊆ ⋃ l, boosts (multiply A l) :=
    fun z hz ↦ mem_iUnion.mpr (h z hz)
  obtain ⟨s,hs⟩ := (pairs_compact k).elim_finite_subcover _ (fun l ↦ boosts_open _) hc
  refine ⟨s.biUnion List.toFinset,?_⟩
  intro η D hd z hz
  obtain ⟨l,hl,hm⟩ := mem_iUnion₂.mp (hs hz)
  obtain ⟨p,hp⟩ := hd.word (l := l)
    (fun a ha ↦ Finset.mem_biUnion.mpr ⟨l,hl,List.mem_toFinset.mpr ha⟩)
  exact ⟨p,hp.symm ▸ hm⟩

end PMix.Wedge
