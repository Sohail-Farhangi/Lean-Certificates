module

public import PCoeff.OrderKink

/-! # The first mismatch supplies distinguished singular cuts in both orders -/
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


theorem two_kinks (ha : A.Nodup) (h : A.Perm B) (he : A ≠ B) :
    ∃ j ∈ A, ∃ i ∈ A, Kink B A j ∧ Kink A B i ∧
      ∀ x : Fin k → ℝ, (∀ a, 0 < x a) → position A x j < position A x i := by
  induction A generalizing B with
  | nil => exact (he (List.Perm.nil_eq h)).elim
  | cons a A ih =>
    cases B with
    | nil => simp at h
    | cons b B =>
      have hb := h.nodup_iff.mp ha
      by_cases hab : a = b
      · subst b
        obtain ⟨hn,ha⟩ := List.nodup_cons.mp ha
        obtain ⟨j,hj,i,hi,h₁,h₂,h₃⟩ :=
          ih ha (List.Perm.cons_inv h) (fun e ↦ he (e ▸ rfl))
        have hi' : i ≠ a := fun e ↦ hn (e ▸ hi)
        have hj' : j ≠ a := fun e ↦ hn (e ▸ hj)
        have hjb := (List.Perm.cons_inv h).mem_iff.mp hj
        refine ⟨j,List.mem_cons_of_mem _ hj,i,List.mem_cons_of_mem _ hi,
          h₁.prepend (List.nodup_cons.mp hb).1 hjb,h₂.prepend hn hi,fun x hx ↦ ?_⟩
        simpa only [position,ite_eq_right hi',ite_eq_right hj',add_lt_add_iff_left] using h₃ x hx
      refine ⟨a,List.mem_cons_self,b,h.mem_iff.mpr List.mem_cons_self,
        kink_first hb (h.mem_iff.mp List.mem_cons_self) (by simpa using (Ne.symm hab)) A,
        kink_first ha (h.mem_iff.mpr List.mem_cons_self) (by simpa using hab) B,fun x hx ↦ ?_⟩
      rw [position,ite_eq_left rfl,position,ite_eq_right (Ne.symm hab)]
      exact add_pos_of_pos_of_nonneg (hx a) (position_nonneg _ _ hx)

end Order

end PMix.Fixed
