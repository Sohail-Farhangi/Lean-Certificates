module

public import PCoeff.InkEdges

/-! # A common width separating first from last steps -/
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


def portion (U : List (Fin k)) (v x : Fin k → ℝ) (j o : Fin k) :=
  if position U v o = 0 ∧ o ≠ j then x o else 0

theorem blank (h : ∀ o ∈ A, v o = 0) : spanLen A v = 0 ∧ ∀ i, position A v i = 0 := by
  induction A with
  | nil => simp [spanLen,position]
  | cons j A ih =>
    obtain ⟨ha,hb⟩ := ih (fun o ho ↦ h o (List.mem_cons_of_mem _ ho))
    have hj := h _ List.mem_cons_self
    simp only [spanLen] at ha
    simp [spanLen,position,hj,ha,hb]

theorem FirstEdge.low (h : FirstEdge U v i) (hn : U.Nodup) (hf : ∀ o, o ∈ U)
    (hx : ∀ o, 0 < x o) (hj : v j = 1) (hi : i ≠ j) :
    position U x i + x i ≤ ∑ o, portion U v x j o := by
  obtain ⟨A,B,rfl,ha⟩ := h
  have hm : i ∉ A := fun g ↦ hn.disjoint g List.mem_cons_self
  have hh := Shape.tip0 (hf i)
    (x:=portion (A++i::B) v x j) (by intro o; unfold portion; split; exact (hx _).le; exact le_rfl)
  have he : spanLen A (portion (A++i::B) v x j) = spanLen A x := by
    refine spanLen_congr fun o ho ↦ ?_
    have hoj : o ≠ j := by intro e; subst j; linarith only [ha o ho,hj]
    simp [portion,position_in _ _ ho,(blank ha).2,hoj]
  rw [spanLen_full hn hf,position_at _ _ hm,he] at hh
  rw [position_at _ _ hm]
  simpa [portion,position_at _ _ hm,(blank ha).1,hi] using hh

end Ink

end Hinge

end Prism
end PMix.Fixed
