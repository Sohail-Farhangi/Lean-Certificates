module
public import Katznelson.Haar
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Logic.Equiv.Fintype

/-! Defect version of the finite marriage condition: add k auxiliary targets to every neighbourhood. -/
@[expose] public section
noncomputable section
namespace Katznelson.Pairing
open Finset MeasureTheory Spacer
open scoped ENNReal Quaternion

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

theorem padded (f : I → Finset I) (h : ∀ s : Finset I, s.card ≤ (s.biUnion f).card + k) :
    ∃ g : I → I ⊕ Fin k, Function.Injective g ∧
      ∀ x y, g x = Sum.inl y → y ∈ f x := by
  let t (x : I) := (f x).disjSum (univ : Finset (Fin k))
  have hc (s : Finset I) : s.card ≤ (s.biUnion t).card := by
    rcases s.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · simp
    have hs : (s.biUnion f).disjSum (univ : Finset (Fin k)) ⊆ s.biUnion t := by
      rintro (y|i) hy
      · obtain ⟨z,hz,h⟩ := mem_biUnion.mp (inl_mem_disjSum.mp hy)
        exact mem_biUnion.mpr ⟨z,hz,inl_mem_disjSum.mpr h⟩
      exact mem_biUnion.mpr ⟨x,hx,inr_mem_disjSum.mpr (mem_univ _)⟩
    apply le_trans _ (card_le_card hs)
    simpa using h s
  obtain ⟨g,hg,he⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hc
  refine ⟨g,hg,fun x y hx => ?_⟩
  have hv := he x
  rw [hx] at hv
  exact inl_mem_disjSum.mp hv

theorem fill (f : I → Finset I) (h : ∀ s : Finset I, s.card ≤ (s.biUnion f).card + k) :
    ∃ σ : Equiv.Perm I, ∀ C : Finset I, (∀ i ∈ C, σ i ∉ f i) → C.card ≤ k := by
  obtain ⟨g,hg,hm⟩ := padded f h
  let J := {i : I // ∃ y, g i = Sum.inl y}
  let w : J → I := fun j => j.property.choose
  have he (j : J) : g j = Sum.inl (w j) := j.property.choose_spec
  have hi : Function.Injective w := fun j l e =>
    Subtype.ext (hg ((he j).trans (by rw [e,he l])))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun j : J => j.val) w
    Subtype.val_injective hi
  refine ⟨σ,fun C hc => ?_⟩
  have aux (i : C) : ∃ a, g i.val = Sum.inr a := by
    cases h' : g i.val with
    | inr a => exact ⟨_,rfl⟩
    | inl b =>
      let j : J := ⟨i.val,b,h'⟩
      exact (hc i.val i.property (hm _ _ ((he j).trans (congrArg Sum.inl (hσ j).symm)))).elim
  choose v hv using aux
  have hinj : Function.Injective v := fun i j e =>
    Subtype.ext (hg ((hv i).trans (by rw [e,hv j])))
  simpa using Fintype.card_le_of_injective _ hinj

end Katznelson.Pairing
end
