module
public import Revision.AWNear

/-! Normalized positive means on bounded real functions, without any countable-additivity assumption. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree Clock
open scoped ComplexConjugate
namespace Walsh

def Bnd {X : Type} (f : X → ℝ) := ∃ C, ∀ x, |f x| ≤ C
namespace Bnd
variable {X : Type} {f g : X → ℝ}
theorem const (a : ℝ) : Bnd (fun _ : X => a) := ⟨|a|,fun _ => le_rfl⟩

theorem add (hf : Bnd f) (hg : Bnd g) : Bnd (fun x => f x + g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun x => (abs_add_le _ _).trans (add_le_add (ha x) (hb x))⟩

theorem scale (hf : Bnd f) (c : ℝ) : Bnd (fun x => c * f x) := by
  obtain ⟨a,ha⟩ := hf
  exact ⟨|c| * a,fun x => (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (ha x) (abs_nonneg _))⟩
end Bnd

structure Mean (X : Type) where
  E : (X → ℝ) → ℝ
  const : ∀ a : ℝ, E (fun _ => a) = a
  add : ∀ {f g}, Bnd f → Bnd g → E (fun x => f x + g x) = E f + E g
  scale : ∀ {f}, Bnd f → ∀ c : ℝ, E (fun x => c * f x) = c * E f
  mono : ∀ {f g}, Bnd f → Bnd g → (∀ x, f x ≤ g x) → E f ≤ E g

namespace Mean
variable {X : Type} (M : Mean X)
def delta (x : X) : Mean X where
  E f := f x
  const _ := rfl
  add _ _ := rfl
  scale _ _ := rfl
  mono _ _ h := h x

theorem bound {f : X → ℝ} {c : ℝ} (h : ∀ x, |f x| ≤ c) : |M.E f| ≤ c := by
  have hf : Bnd f := ⟨_,h⟩
  exact abs_le.mpr ⟨(M.const (-c)).symm.trans_le
      (M.mono (Bnd.const _) hf fun x => (abs_le.mp (h x)).1),
    (M.mono hf (Bnd.const c) fun x => (abs_le.mp (h x)).2).trans_eq (M.const c)⟩

end Mean
end Walsh

end Katznelson.Lifting.Averaging
end
