module

public import PCoeff.HingeRotate

/-! # Two rotations from a reversed adjacent pair to a fan -/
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


def Can (r : Rows (Fin k)) := ∃ p i j w, Reach r p ∧ Fan p i j w

theorem reverse_pair (hr : Reach r p)
    (h : Axis p a b (A ++ [i,w]) (B ++ w :: i :: C)) : Can r := by
  have h1 := turnT (A:=a::(A++[i,w])) (w:=b) (B:=[]) (C:=B++[w,i])
    (D:=C++[a]) h.1 h.2.2.1 (by simpa using h.2.2.2)
  have h2 := turnB (A:=b::(C++a::(B++[w]))) (w:=i) (B:=a::A) (C:=[w]) (D:=[b])
    (h1.valid h.1) (by simp) (by simp)
  refine ⟨_,i,b,w,chain hr (chain h1 h2),⟨h2.valid (h1.valid h.1),?_,?_⟩,?_⟩
  · exact ⟨a::(A++[i,b]),by simp⟩
  · exact ⟨b::(C++a::B),by simp⟩
  · exact ⟨a::A,by simp⟩

end Hinge

end Prism
end PMix.Fixed
