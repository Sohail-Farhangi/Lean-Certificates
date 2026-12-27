module
public import Revision.XQChop

/-! Separating the zero label from the proper differenced family; the exact data needed to extend a configuration. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial
variable {F P : Finset Pol} {b : Pol} {d : ℕ}

variable {X : Type} [MetricSpace X] {T : System X} {V : Pol → Set X} {W : Set X} {x : X}

theorem release_chop {D : Finset ℤ} {n : ℤ} {y : X}
    (hy : y ∈ V 0)
    (h : ∀ p ∈ chop F D b, T (p.eval n) y ∈ V p)
    {p} (hp : p ∈ F) {a} (ha : a ∈ D) :
    T ((bend p a).eval n) (T (-(b.eval n)) y) ∈ V (bend p a - b) := by
  rw [← T.add,←sub_eq_add_neg,← eval_sub]
  by_cases he : bend p a - b = 0
  · rwa [he,eval_zero,T.zero]
  exact h _ (chop_mem.mpr ⟨he,p,hp,a,ha,rfl⟩)

def Advancement (T : System X) (F P : Finset Pol) (D : Finset ℤ)
    (V : Pol → Set X) (W : Set X) (l : ℤ) :=
  ∃ n : ℤ, l ≤ n ∧ ∃ z ∈ W,
     (∀ p ∈ F, T (p.eval n) z ∈ V p) ∧
     (∀ a ∈ D, ∀ p ∈ F, T ((bend p a).eval n) z ∈ V 0) ∧
     ∀ a ∈ insert 0 D, ∀ q ∈ P, T ((bend q a).eval n) z ∈ W


end Katznelson.Progression
end
