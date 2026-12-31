module

public import PCoeff.CoilLaid
public import PCoeff.CoilUnit

/-! # Solitary rows have no individual one-letter blocks -/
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


theorem no_block (hs : Solitary r) (h : Realm r a b (A ++ U ++ X) (B ++ U.reverse ++ Y))
    (he : A.Perm B) (hu : U ≠ []) : 2 ≤ U.length := by
  cases U with
  | nil => contradiction
  | cons i U =>
    cases U with
    | nil => exact (no_unit (i:=i) (C:=X) (D:=Y) hs (by simpa using h) he).elim
    | cons => simp

end Coil
end Hinge
end Prism
end PMix.Fixed
