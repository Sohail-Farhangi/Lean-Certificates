module

public import PCoeff.FlagEmbed
public import PCoeff.Reducible

/-! # A descending adjacent pair of letters in distinct orderings -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}

open Matrix Finset
open scoped Matrix
variable {j : Fin k} {v : List (Arrow (Fin k))}


def Descent (A B : List (Fin k)) :=
  ∃ i ∈ A, ∃ j ∈ A, ∀ x : Fin k → ℝ, (∀ a, 0 < x a) →
    position A x i + x i = position A x j ∧ position B x j < position B x i

theorem after_first (ha : A.Nodup) (hh : b ∈ A) (hb : A.head? ≠ some b)
    (V : List (Fin k)) : Descent A (b::V) := by
  obtain ⟨L,R,rfl,hl⟩ := List.eq_append_cons_of_mem hh
  induction L using List.reverseRecOn with
  | nil => exact (hb rfl).elim
  | append_singleton L i _ =>
    have hi : i ∉ L := fun h ↦ (List.nodup_append'.mp ha).1.disjoint h List.mem_cons_self
    have hne : i ≠ b := fun h ↦ hl (List.mem_append_right _ (by simp [h]))
    refine ⟨i,List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self),
      b,List.mem_append_right _ List.mem_cons_self,fun x hx ↦ ⟨?_,?_⟩⟩
    · rw [position_at _ _ hl,List.append_assoc,List.singleton_append,position_at _ _ hi]
      simp [spanLen]
    rw [position,ite_eq_left rfl,position,ite_eq_right hne]
    exact add_pos_of_pos_of_nonneg (hx b) (position_nonneg _ _ hx)

end Order

end PMix.Fixed
