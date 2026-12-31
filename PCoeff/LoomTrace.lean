module

public import PCoeff.LoomShift

/-! # Reading a coloring along the two ordered rows -/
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

open Rank
variable {α : Type} [Fintype α] {Y Z : α → ℝ} {F' : α → Fin k} {K : Fin k → List α} {m n : ℕ}


def tint (K : Fin k → List α) (c : α → Bool) (i : Fin k) := (K i).map c

theorem invariant (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : ∀ i, Y i ∈ piece p.top x (F' i)) (hy : Function.Injective Y)
    (φ : Equiv.Perm α) (he : ∀ i j, p.iet x (Y i) ≤ p.iet x (Y j) → Y (φ i) ≤ Y (φ j))
    (c : α → Bool) :
    Agree p (tint (samples F' Y) c) ↔ ∀ i, c (φ i) = c i := by
  have hh := reproduce hp hx ha hy φ he
  unfold Agree tint
  rw [← List.map_flatMap,← List.map_flatMap,← hh,List.map_map,List.map_inj_left]
  exact ⟨fun h i ↦ h i (seen (fun j ↦ (hp.2.2 j).2) i),fun h i _ ↦ h i⟩

end Thread

end Hinge

end Prism
end PMix.Fixed
