module

public import PCoeff.CoilJoined

/-! # Four successive endpoint deletions -/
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


theorem strip8 (h : 8 ≤ U.length) :
    ∃ (d₁ d₂ d₃ d₄ d₅ d₆ d₇ d₈ : Fin k) (L : List (Fin k)),
    U = d₁ :: d₂ :: d₃ :: d₄ :: (L ++ [d₅,d₆,d₇,d₈]) := by
  obtain ⟨i,j,A,rfl⟩ := strip (U:=U) (by omega)
  obtain ⟨o,w,B,rfl⟩ := strip (U:=A) (by simp at h; omega)
  obtain ⟨c,d,C,rfl⟩ := strip (U:=B) (by simp at h; omega)
  obtain ⟨e,b,L,rfl⟩ := strip (U:=C) (by simp at h; omega)
  exact ⟨i,o,c,e,b,d,w,j,L,by simp⟩

end Coil
end Hinge
end Prism
end PMix.Fixed
