module
public import Revision.XUWitness

/-! §29. Translating a finite pattern does not change the return test. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper.Configurations
open Finset
open Set Filter Topology Function MeasureTheory
open TopologicalSpace

open Paper
variable {X : Type} [TopologicalSpace X] (T : System X) (U : Set X)

def block (F : Finset ℤ) : Set X := {x | ∀ a ∈ F, T a x ∈ U}

def translate (F : Finset ℤ) (b : ℤ) := F.image (· + b)
def invariant (A : Set (Finset ℤ)) :=
  ∀ F ∈ A, F.Nonempty ∧ ∀ b : ℤ, translate F b ∈ A

def Good (A : Set (Finset ℤ)) (S : System X) :=
  ∀ V : Set X, IsOpen V → V.Nonempty → ∃ F ∈ A, (block S V F).Nonempty

def closureByShifts (A : Set (Finset ℤ)) :=
  {F | ∃ G ∈ A, ∃ b : ℤ, F = translate G b}

theorem block_translate (F : Finset ℤ) (b : ℤ) :
    block T U (translate F b) = T b ⁻¹' (block T U F) := by
  ext x
  simp only [block,translate,Set.mem_ofPred_eq,Set.mem_preimage,Finset.forall_mem_image,T.add]

theorem translate_hit (F : Finset ℤ) (b : ℤ) :
    (block T U (translate F b)).Nonempty ↔ (block T U F).Nonempty := by
  rw [block_translate]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨T b x,hx⟩
  · rintro ⟨x,hx⟩
    refine ⟨T (-b) x,?_⟩
    rw [Set.mem_preimage,← T.add,add_neg_cancel,T.zero]
    exact hx

theorem good_shifts (A : Set (Finset ℤ)) : Good (closureByShifts A) T ↔ Good A T := by
  constructor
  · intro h V hv hn
    obtain ⟨_,⟨F,hf,b,rfl⟩,hit⟩ := h V hv hn
    exact ⟨F,hf,(translate_hit T V F b).mp hit⟩
  · intro h V hv hn
    obtain ⟨F,hf,hit⟩ := h V hv hn
    exact ⟨translate F 0,⟨F,hf,0,rfl⟩,(translate_hit T V F 0).mpr hit⟩

end Katznelson.Paper.Configurations
end
