module
public import Revision.AWNormalize
public import Revision.AWSelect
public import Revision.AWDescent

/-! The normalized bracket satisfies the descendant condition, including the contribution from the zero polynomial. -/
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
variable {Z : Process} {M : Mean Key}
def support (l : Track Z) : Set Col := insert 0 (Prod.fst '' {u | u ∈ l})

theorem finite_support (l : Track Z) : (support l).Finite :=
  (l.finite_toSet.image _).insert _

theorem fit_self (l : Track Z) : Fit (support l) l :=
  fun u hu => Or.inr ⟨u,hu,rfl⟩

theorem support_cases {l : Track Z} {q : Col} (hq : q ∈ support (normalized l)) :
    q = 0 ∨ ∃ u ∈ l, center u.1 = q := by
  rcases hq with rfl|⟨u,hu,rfl⟩
  · exact Or.inl rfl
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  exact Or.inr ⟨v,hv,rfl⟩

theorem norms (l : Track Z) : ∀ q ∈ support (normalized l), Normal q := by
  intro q hq
  rcases support_cases hq with rfl|⟨u,_,rfl⟩
  · exact normal_zero
  exact centered _

theorem descends {p : Col} {l : Track Z} {F : Set Col} (hn : ∀ q ∈ F, Normal q)
    (hz : 0 ∈ F) (hp : p ≠ 0) (h : Fit (F \ {p}) l) (y : ℕ → Field Z) :
    Next F p (support (normalized (bracket p l y))) := by
  intro q hq
  rcases support_cases hq with rfl|⟨u,hu,rfl⟩
  · exact ⟨0,hz,Ne.symm hp,fun k _ => Near.refl k 0⟩
  rcases List.mem_append.mp hu with hu|hu
  · rcases List.mem_append.mp hu with hu|hu
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
      obtain ⟨ha,hb⟩ := h v hv
      have he : Normal (push v.1) := fun x => hn _ ha (tail x)
      exact ⟨v.1,ha,hb,fun k _ => by
        change Near k (center (push v.1)) (push v.1)
        rw [center_of_normal he]; exact Near.refl _ _⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact ⟨v.1,(h _ hv).1,(h _ hv).2,lower p v.1⟩
  rw [List.mem_singleton] at hu
  subst u
  exact ⟨0,hz,Ne.symm hp,lower p 0⟩
end Walsh

end Katznelson.Lifting.Averaging
end
