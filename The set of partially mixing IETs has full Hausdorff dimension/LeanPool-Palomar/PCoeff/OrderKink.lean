module

public import PCoeff.Descent

/-! # An interior break with prescribed right label -/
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


def Kink (A B : List (Fin k)) (j : Fin k) :=
  ∃ i ∈ A, ∀ x : Fin k → ℝ, (∀ a, 0 < x a) →
    position A x i + x i = position A x j ∧ position B x j < position B x i

theorem Kink.prepend (hn : a ∉ A) (hj : j ∈ A) (h : Kink A B j) :
    Kink (a::A) (a::B) j := by
  obtain ⟨i,hi,hd⟩ := h
  have hi' : i ≠ a := fun e ↦ hn (e ▸ hi)
  have hj' : j ≠ a := fun e ↦ hn (e ▸ hj)
  refine ⟨i,List.mem_cons_of_mem _ hi,fun x hx ↦ ?_⟩
  simpa only [position,ite_eq_right hi',ite_eq_right hj',add_assoc,add_right_inj,add_lt_add_iff_left]
    using hd x hx

theorem kink_first (ha : A.Nodup) (hh : b ∈ A) (hb : A.head? ≠ some b)
    (V : List (Fin k)) : Kink A (b::V) b := by
  obtain ⟨L,R,rfl,hl⟩ := List.eq_append_cons_of_mem hh
  induction L using List.reverseRecOn with
  | nil => exact (hb rfl).elim
  | append_singleton L i _ =>
    have hi : i ∉ L := fun h ↦ (List.nodup_append'.mp ha).1.disjoint h List.mem_cons_self
    have hne : i ≠ b := fun h ↦ hl (List.mem_append_right _ (by simp [h]))
    refine ⟨i,List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self),
      fun x hx ↦ ⟨?_,?_⟩⟩
    · rw [position_at _ _ hl,List.append_assoc,List.singleton_append,position_at _ _ hi]
      simp [spanLen]
    rw [position,ite_eq_left rfl,position,ite_eq_right hne]
    exact add_pos_of_pos_of_nonneg (hx b) (position_nonneg _ _ hx)


end Order

end PMix.Fixed
