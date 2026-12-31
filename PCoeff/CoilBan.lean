module

public import PCoeff.CoilLengths
public import PCoeff.CoilJoined
public import PCoeff.CoilPair33
public import PCoeff.CoilPair37
public import PCoeff.CoilPair73
public import PCoeff.CoilPair77

/-! # Ruling out two odd blocks of lengths three or seven -/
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


theorem Joined.ban33 (h : Joined r U V) (hs : Solitary r)
    (hu : U.length = 3) (hv : V.length = 3) : False := by
  obtain ⟨a,b,A,B,C,D,P,Q,h,_,hg⟩ := h
  obtain ⟨d₁,d₂,d₃,rfl⟩ := len3 hu
  obtain ⟨d₄,d₅,d₆,rfl⟩ := len3 hv
  exact pair33 (a:=a) (b:=b) (P:=P) (Q:=Q) (A₁:=A) (B₁:=B)
    (d₁:=d₁) (d₂:=d₂) (d₃:=d₃) (d₄:=d₄) 
    (d₅:=d₅) (d₆:=d₆)
    hs (by simpa using h) hg

theorem Joined.ban37 (h : Joined r U V) (hs : Solitary r)
    (hu : U.length = 3) (hv : V.length = 7) : False := by
  obtain ⟨a,b,A,B,C,D,P,Q,h,_,hg⟩ := h
  obtain ⟨d₁,d₂,d₃,rfl⟩ := len3 hu
  obtain ⟨d₄,d₅,d₆,d₇,d₈,d₉,d₁₀,rfl⟩ := len7 hv
  exact pair37 (a:=a) (b:=b) (P:=P) (Q:=Q) (A₁:=A) (B₁:=B)
    (d₁:=d₁) (d₂:=d₂) (d₃:=d₃) (d₄:=d₄) 
    (d₅:=d₅) (d₆:=d₆) (d₇:=d₇) (d₈:=d₈) (d₉:=d₉) (d₁₀:=d₁₀)
    hs (by simpa using h) hg

theorem Joined.ban73 (h : Joined r U V) (hs : Solitary r)
    (hu : U.length = 7) (hv : V.length = 3) : False := by
  obtain ⟨a,b,A,B,C,D,P,Q,h,_,hg⟩ := h
  obtain ⟨d₁,d₂,d₃,d₄,d₅,d₆,d₇,rfl⟩ := len7 hu
  obtain ⟨d₈,d₉,d₁₀,rfl⟩ := len3 hv
  exact pair73 (a:=a) (b:=b) (P:=P) (Q:=Q) (A₁:=A) (B₁:=B)
    (d₁:=d₁) (d₂:=d₂) (d₃:=d₃) (d₄:=d₄) 
    (d₅:=d₅) (d₆:=d₆) (d₇:=d₇) (d₈:=d₈) (d₉:=d₉) (d₁₀:=d₁₀)
    hs (by simpa using h) hg

theorem Joined.ban77 (h : Joined r U V) (hs : Solitary r)
    (hu : U.length = 7) (hv : V.length = 7) : False := by
  obtain ⟨a,b,A,B,C,D,P,Q,h,_,hg⟩ := h
  obtain ⟨d₁,d₂,d₃,d₄,d₅,d₆,d₇,rfl⟩ := len7 hu
  obtain ⟨d₈,d₉,d₁₀,d₁₁,d₁₂,d₁₃,d₁₄,rfl⟩ := len7 hv
  exact pair77 (a:=a) (b:=b) (P:=P) (Q:=Q) (A₁:=A) (B₁:=B)
    (d₁:=d₁) (d₂:=d₂) (d₃:=d₃) (d₄:=d₄) 
    (d₅:=d₅) (d₆:=d₆) (d₇:=d₇) (d₈:=d₈) (d₉:=d₉) (d₁₀:=d₁₀) (d₁₁:=d₁₁) (d₁₂:=d₁₂) (d₁₃:=d₁₃) (d₁₄:=d₁₄)
    hs (by simpa using h) hg

end Coil
end Hinge
end Prism
end PMix.Fixed
