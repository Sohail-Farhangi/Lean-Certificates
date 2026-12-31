module

public import PCoeff.InkTrace

/-! # Reaching an active end without moving any active letter -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Ink
variable {F' : ℝ → ℝ} {n : ℕ} {y : Fin k → ℝ} {C D E : List (Fin k)}


variable {e : Arrow (Fin k)}

theorem visible (h : LastEdge (A++[i]) v j) (hi : v i ≠ 0) (hj : v j ≠ 0) :
    i = j := by
  obtain ⟨B,hB⟩ := (mark hj).mp h
  have h₀ : trace v (A++[i]) = trace v A ++ [i] := by simp [trace,hi]
  have he := List.append_inj_right' (h₀.symm.trans hB) (by rfl)
  exact (List.cons.inj he).1

theorem invisible (h : Step p e q) (he : v e.loser = 0) :
    trace v p.top = trace v q.top ∧ trace v p.bottom = trace v q.bottom := by
  obtain ⟨σ,m,n⟩ := e
  obtain ⟨_,A,B,C,_,_,rfl,rfl⟩ := h
  change v n = 0 at he
  cases σ <;> simp [trace,orient,he,List.filter_cons]

theorem unchanged (h : Walk p l q) (he : ∀ e ∈ l, v e.loser = 0) :
    trace v p.top = trace v q.top ∧ trace v p.bottom = trace v q.bottom := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons h _ ih =>
    have hf := invisible h (he _ List.mem_cons_self)
    have hg := ih (fun e he' ↦ he e (List.mem_cons_of_mem _ he'))
    exact ⟨hf.1.trans hg.1,hf.2.trans hg.2⟩

end Ink

end Hinge

end Prism
end PMix.Fixed
