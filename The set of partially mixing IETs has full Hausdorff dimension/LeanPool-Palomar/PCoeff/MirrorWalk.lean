module

public import PCoeff.CordArea

/-! # Reflecting a Rauzy run -/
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

namespace Mirror
open Shape Thread
variable {e : Arrow (Fin k)} {X y v : Fin k → ℝ} {C : List (Fin k)}


def side : Side → Side
  | .top => .bottom
  | .bottom => .top

def change (e : Arrow (Fin k)) : Arrow (Fin k) := ⟨side e.side,e.winner,e.loser⟩

theorem step (h : Step p e q) : Step (turn p) (change e) (turn q) := by
  obtain ⟨σ,w,i⟩ := e
  obtain ⟨hi,A,B,C,hb,hc,rfl,rfl⟩ := h
  exact ⟨hi,A,B,C,hb,hc,by cases σ <;> rfl,by cases σ <;> rfl⟩

theorem walk (h : Walk p l q) : Walk (turn p) (l.map change) (turn q) := by
  induction h with
  | nil => exact .nil _
  | cons he _ ih => exact .cons (step he) ih

theorem mat (l : List (Arrow (Fin k))) : product ℝ (l.map change) = product ℝ l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    change (change e).matrix ℝ * product ℝ (l.map change) = _
    rw [ih]
    rfl

theorem reach (h : Reach p q) : Reach (turn p) (turn q) := by
  obtain ⟨l,h⟩ := h
  exact ⟨_,walk h⟩

theorem widths (h : Walk p l q) (hw : Widths l x y) : Widths (l.map change) x y := by
  rw [(walk h).width_iff,mat]
  exact h.width_iff.mp hw

end Mirror

end Hinge

end Prism
end PMix.Fixed
