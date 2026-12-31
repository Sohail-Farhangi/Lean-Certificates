module

public import PCoeff.CoilLengths
public import PCoeff.CoilJoined
public import PCoeff.CoilFiveRight
public import PCoeff.CoilFiveLeft

/-! # A five-letter block beside any other nontrivial block -/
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


theorem Joined.five₁ (h : Joined r U V) (hs : Solitary r)
    (hu : U.length = 5) (hv : 2 ≤ V.length) : False := by
  obtain ⟨a,b,A,B,C,D,P,Q,h,he,_⟩ := h
  obtain ⟨d₁,d₂,d₃,d₄,d₅,rfl⟩ := len5 hu
  obtain ⟨d₆,d₇,N,rfl⟩ := strip hv
  exact fiveRight (a:=a) (b:=b) (P:=P) (Q:=Q) (A₃:=C) (B₃:=D) (A₂:=N) (B₂:=N.reverse)
    (d₁:=d₁) (d₂:=d₂) (d₃:=d₃) (d₄:=d₄) (d₅:=d₅) (d₆:=d₆) (d₇:=d₇)
    hs (by simpa using h) he

theorem Joined.five₂ (h : Joined r U V) (hs : Solitary r)
    (hu : 2 ≤ U.length) (hv : V.length = 5) : False := by
  obtain ⟨a,b,A,B,C,D,P,Q,h,he,hg⟩ := h
  obtain ⟨d₁,d₂,d₃,d₄,d₅,rfl⟩ := len5 hv
  obtain ⟨d₆,d₇,N,rfl⟩ := strip hu
  exact fiveLeft (a:=a) (b:=b) (P:=P) (Q:=Q)
    (d₁:=d₁) (d₂:=d₂) (d₃:=d₃) (d₄:=d₄) (d₅:=d₅) (d₆:=d₆) (d₇:=d₇)
    hs (by simpa using h) hg (List.reverse_perm N).symm he

end Coil
end Hinge
end Prism
end PMix.Fixed
