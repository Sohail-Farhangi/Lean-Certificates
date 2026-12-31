module

public import PCoeff.CoilAccord

/-! # Tiles with no odd block and tiles with one distinguished block -/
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

variable {a b c d e : Fin k} {C D E F : List (Fin k)}


namespace Coil
variable {P Q X Y L R M N : List (Fin k)}

variable {n m : ℕ} {J K P₁ P₂ Q₁ Q₂ : List (Fin k)}


inductive EvenRow : List (Fin k) → List (Fin k) → Prop
  | nil : EvenRow [] []
  | add {U X Y : List (Fin k)} : U.length % 2 = 0 → EvenRow X Y →
      EvenRow (U++X) (U.reverse++Y)

theorem EvenRow.perm (h : EvenRow X Y) : X.Perm Y := by
  induction h with
  | nil => simp
  | @add U _ _ _ _ ih => exact (List.reverse_perm U).symm.append ih

def Pattern (X Y : List (Fin k)) :=
  EvenRow X Y ∨ ∃ A B U C D, EvenRow A B ∧ EvenRow C D ∧ U.length % 4 = 3 ∧
    X = A ++ U ++ C ∧ Y = B ++ U.reverse ++ D

end Coil
end Hinge
end Prism
end PMix.Fixed
