module

public import PCoeff.CoilNoBlock

/-! # Testing a potential equal-height letter by its two prefix sets -/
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


theorem unit_test (hs : Solitary r) (h : Realm r a b (A ++ i :: C) (B ++ i :: D))
    (he : ∀ j, j ∈ A ↔ j ∈ B) : False :=
  no_unit hs h ((List.perm_ext_iff_of_nodup (List.nodup_append.mp h.clean.1).1
    (List.nodup_append.mp h.clean.2).1).mpr he)

end Coil
end Hinge
end Prism
end PMix.Fixed
