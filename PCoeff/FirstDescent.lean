module

public import PCoeff.Descent

/-! # Taking the first place where the two orders differ -/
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


theorem descent (ha : A.Nodup) (h : A.Perm B) (he : A ≠ B) : Descent A B := by
  induction A generalizing B with
  | nil => exact (he (List.Perm.nil_eq h)).elim
  | cons a A ih =>
    cases B with
    | nil => simp at h
    | cons b B =>
      by_cases hab : a = b
      · subst b
        obtain ⟨hn,ha⟩ := List.nodup_cons.mp ha
        obtain ⟨i,hi,j,hj,hd⟩ :=
          ih ha (List.Perm.cons_inv h) (fun e ↦ he (e ▸ rfl))
        have hi' : i ≠ a := fun e ↦ hn (e ▸ hi)
        have hj' : j ≠ a := fun e ↦ hn (e ▸ hj)
        refine ⟨i,List.mem_cons_of_mem _ hi,j,List.mem_cons_of_mem _ hj,fun x hx ↦ ?_⟩
        simpa only [position,ite_eq_right hi',ite_eq_right hj',add_assoc,add_right_inj,add_lt_add_iff_left]
          using hd x hx
      exact after_first ha (h.mem_iff.mpr List.mem_cons_self) (by simpa using hab) B

end Order

end PMix.Fixed
