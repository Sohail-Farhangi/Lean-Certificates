module

public import PCoeff.CoilStrip
public import PCoeff.CoilCutLeft

/-! # Subtracting eight from the second length -/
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


theorem Joined.shrinkLeft (h : Joined r U V) (hs : 8 ≤ V.length) (ht : 2 ≤ U.length) :
    ∃ L, Joined r U L ∧ L.length + 8 = V.length := by
  obtain ⟨a,b,A,B,C,D,P,Q,h,he,hg⟩ := h
  obtain ⟨d₉,d₁₀,N,hN⟩ := strip ht
  obtain ⟨d₁,d₂,d₃,d₄,d₅,d₆,d₇,d₈,L,rfl⟩ := strip8 hs
  have hv := cutLeft (r:=r) (a:=a) (b:=b) (P:=P) (Q:=Q)
    (A₁:=A) (B₁:=B) (A₂:=N) (B₂:=N.reverse) (A₃:=L) (B₃:=L.reverse) (A₄:=C) (B₄:=D)
    (d₁:=d₁) (d₂:=d₂) (d₃:=d₃) (d₄:=d₄) (d₅:=d₅) 
    (d₆:=d₆) (d₇:=d₇) (d₈:=d₈) (d₉:=d₉) (d₁₀:=d₁₀)
    (by simpa [hN] using h)
  have h₁ := swapped d₁ d₈ d₃ d₆
  refine ⟨L,?_,by simp⟩
  exact ⟨a,b,A,B,C++[d₁,d₈,d₃,d₆],D++[d₈,d₁,d₆,d₃],
    [d₅,d₄,d₇,d₂]++P,[d₄,d₅,d₂,d₇]++Q,by simpa [hN] using hv,he,hg.append h₁⟩

end Coil
end Hinge
end Prism
end PMix.Fixed
