module
public import Katznelson.Freeze

/-! Reverse recursion fixes the graph sizes before the two list-color arguments. -/
@[expose] public section
noncomputable section
namespace Katznelson.DualGraph
open Finset
open Set TopologicalSpace Filter Topology Function


theorem quota (n s t : ℕ) (V : ℕ → Type) [∀ k, Fintype (V k)] :
    ∃ Q : Fin n → ℕ, ∀ i, s ^ Fintype.card (Later (fun j => V (Q j)) i) ≤ Q i ∧
      t ^ Fintype.card (Later (fun j => V (Q j)) i) ≤ Q i := by
  let f (i : Fin n) (g : ∀ j : Fin n, i < j → ℕ) :=
    let a := Fintype.card (∀ j : {j : Fin n // i < j}, V (g j.val j.property))
    max (s^a) (t^a)
  let wf : WellFounded (fun j i : Fin n => i < j) := wellFounded_gt
  let Q := wf.fix (C := fun _ => ℕ) f
  refine ⟨Q,fun i => ?_⟩
  have he : Q i = f i (fun j _ => Q j) := WellFounded.fix_eq _ _ _
  exact ⟨(le_max_left _ _).trans he.ge,(le_max_right _ _).trans he.ge⟩

end Katznelson.DualGraph
end
