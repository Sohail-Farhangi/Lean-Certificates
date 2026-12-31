module

public import PCoeff.CoilInside
public import PCoeff.CoilLetters
public import PCoeff.CoilOpposed

/-! # The shortest unfinished pair ends in a reversed block -/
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


theorem Least.opposition (h : Least r a b n X Y (L.length + R.length))
    (hp : Prefix r a b n X Y (A ++ j :: (L ++ [i])) (B ++ i :: (R ++ [j]))) :
    R = L.reverse := by
  refine opposed (inner_clean hp.clean.1) (inner_clean hp.clean.2)
    (fun _ ↦ (h.perm hp).mem_iff) ?_
  rintro ⟨d,e,U,V,P,C,D,Q,rfl,rfl⟩
  exact h.inside hp

end Coil
end Hinge
end Prism
end PMix.Fixed
