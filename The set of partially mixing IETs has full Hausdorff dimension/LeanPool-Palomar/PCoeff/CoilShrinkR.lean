module

public import PCoeff.CoilStrip
public import PCoeff.CoilCutRight

/-! # Subtracting eight from the first length -/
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


theorem Joined.shrinkRight (h : Joined r U V) (hs : 8 ≤ U.length) (ht : 2 ≤ V.length) :
    ∃ L, Joined r L V ∧ L.length + 8 = U.length := by
  obtain ⟨a,b,A,B,C,D,P,Q,h,he,hg⟩ := h
  obtain ⟨d₉,d₁₀,N,hN⟩ := strip ht
  obtain ⟨d₁,d₂,d₃,d₄,d₅,d₆,d₇,d₈,L,rfl⟩ := strip8 hs
  have hv := cutRight (r:=r) (a:=a) (b:=b) (P:=P) (Q:=Q)
    (A₁:=A) (B₁:=B) (A₂:=N) (B₂:=N.reverse) (A₃:=L) (B₃:=L.reverse) (A₄:=C) (B₄:=D)
    (d₁:=d₁) (d₂:=d₂) (d₃:=d₃) (d₄:=d₄) (d₅:=d₅) 
    (d₆:=d₆) (d₇:=d₇) (d₈:=d₈) (d₉:=d₉) (d₁₀:=d₁₀)
    (by simpa [hN] using h)
  have h₁ := swapped d₁ d₈ d₃ d₆
  have h₂ := swapped d₅ d₄ d₇ d₂
  refine ⟨L,?_,by simp⟩
  exact ⟨a,b,A++[d₁,d₈,d₃,d₆],B++[d₈,d₁,d₆,d₃],
    [d₅,d₄,d₇,d₂]++C,[d₄,d₅,d₂,d₇]++D,P,Q,by simpa [hN] using hv,he.append h₁,h₂.append hg⟩

end Coil
end Hinge
end Prism
end PMix.Fixed
