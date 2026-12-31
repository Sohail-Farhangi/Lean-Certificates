module

public import PCoeff.CoilLeast

/-! # A switch entirely inside the two interiors -/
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


theorem Least.inside (h : Least r a b n X Y
    ((U++d::(V++e::P)).length + (C++d::(D++e::Q)).length))
    (hp : Prefix r a b n X Y (A ++ j :: ((U++d::(V++e::P)) ++ [i]))
      (B ++ i :: ((C++d::(D++e::Q)) ++ [j]))) : False := by
  have ha : Prefix r a b n X Y ((A ++ j :: U) ++ d :: (V ++ e :: (P++[i])))
      ((B ++ i :: C) ++ d :: (D ++ e :: (Q++[j]))) := by simpa using hp
  refine h ((U++d::P).length + (C++d::Q).length) (by simp; omega) ?_
  exact ⟨i,j,V++e::A,D++e::B,U++d::P,C++d::Q,by simpa using ha.switch,rfl⟩

end Coil
end Hinge
end Prism
end PMix.Fixed
