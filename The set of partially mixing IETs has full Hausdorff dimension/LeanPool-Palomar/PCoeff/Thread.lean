module

public import PCoeff.InkAll
public import PCoeff.RankLoop

/-! # Two-color words for finite orbits -/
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

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}


def Agree (p : Rows (Fin k)) (C : Fin k → List Bool) : Prop :=
  p.top.flatMap C = p.bottom.flatMap C

def size (C : Fin k → List Bool) (i : Fin k) : ℝ := (C i).length

def count (b : Bool) (C : Fin k → List Bool) (i : Fin k) : ℝ := (C i).count b

def Solid (p : Rows (Fin k)) (x : Fin k → ℝ) : Prop :=
  ∀ C, size C = x → Agree p C → count true C = 0 ∨ count true C = x

theorem agree_orient {s : Side} : Agree (orient s A B) C ↔ A.flatMap C = B.flatMap C := by
  cases s <;> simp [Agree,orient,eq_comm]

theorem count_pos (b : Bool) (C : Fin k → List Bool) (i : Fin k) :
    0 ≤ count b C i := Nat.cast_nonneg _

theorem total (L : List Bool) : L.count true + L.count false = L.length := by
  induction L with
  | nil => simp
  | cons a L ih => cases a <;> simp <;> omega

theorem size_eq (C : Fin k → List Bool) : size C = count true C + count false C := by
  funext i; simp only [size,Pi.add_apply,count,← Nat.cast_add,total]

theorem size_zero (i : Fin k) : size C i = 0 ↔ C i = [] := by
  simp [size]

end Thread

end Hinge

end Prism
end PMix.Fixed
