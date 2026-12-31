module

public import PCoeff.IslandPlan

/-! # Finite shared names for ordinary and prescribed symbols -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Islands
open Finset PMix.Window PMix.Fixed.Beds
open scoped Classical
variable {Q P : ℕ → ℕ} {K b n m i j s : ℕ} {β : Type} (Y : ℤ → β)


theorem names (h : (Set.range Y).Finite) {ι : Type} [Fintype ι] (f : ι → β) :
    ∃ m : ℕ, ∃ L : Fin m → β, ∃ g : ι → Fin m, ∃ Z : ℤ → Fin m,
      L ∘ g = f ∧ L ∘ Z = Y := by
  let S := Set.range f ∪ Set.range Y
  have hs : S.Finite := (Set.finite_range f).union h
  let := hs.fintype
  let e := Fintype.equivFin S
  refine ⟨_,fun i ↦ (e.symm i).val,fun i ↦ e ⟨f i,Or.inl (Set.mem_range_self _)⟩,
    fun t ↦ e ⟨Y t,Or.inr (Set.mem_range_self _)⟩,?_,?_⟩ <;> funext x <;> simp

theorem mapped {α : Type} (L : β → α) (Q P : ℕ → ℕ) (f : ℕ → β) :
    L ∘ insertAt Y Q P f = insertAt (L ∘ Y) Q P (L ∘ f) := by
  funext j
  by_cases h : ∃ i, On Q P i j <;> simp [insertAt,plan,h]

end Islands

end PMix.Fixed
