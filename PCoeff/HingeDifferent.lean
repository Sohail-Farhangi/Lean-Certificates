module

public import PCoeff.HingeRotate

/-! # A common interior tail would give coincident heights -/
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


theorem different (hs : Solitary r) (hp : Reach r p)
    (h : Axis p a b (A ++ [i]) (B ++ [i])) : False := by
  have hq := turnT (A:=a::(A++[i])) (B:=[]) (C:=B++[i]) (D:=[a]) (w:=b) h.1
    h.2.2.1 h.2.2.2
  let q : Rows (Fin k) := ⟨a::((A++[i])++[b]), b::a::(B++[i])⟩
  have hqr : Reach r q := chain hp hq
  have hl : Loop (Shape.turn q) b i :=
    ⟨Shape.valid_turn (hq.valid h.1),⟨b::a::B,rfl⟩,⟨a::A,by simp [q,Shape.turn]⟩⟩
  apply (h.mid (i:=i) (by simp)).1
  apply hs q hqr
  intro z
  have he := hl.height_w z
  rw [Shape.height_turn,Pi.neg_apply] at he
  have ht : height q z a = -z b := by
    simp [q,height_eq,Suspend.up,dn,position,h.2.1]
  rw [ht]
  linarith

end Hinge

end Prism
end PMix.Fixed
