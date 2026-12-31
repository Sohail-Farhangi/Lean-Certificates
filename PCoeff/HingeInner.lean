module

public import PCoeff.HingeRotate

/-! # The inner switch as four tail rotations -/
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


theorem innerMove (h : Axis p a b (A ++ i :: (B ++ j :: C)) (D ++ i :: (E ++ j :: F))) :
    ∃ q, Reach p q ∧ Axis q a b (B ++ j :: (A ++ i :: C)) (E ++ j :: (D ++ i :: F)) := by
  have h1 := turnT (A:=a::(A ++ i :: (B ++ j :: C))) (B:=[]) (w:=b)
    (C:=D++[i]) (D:=E ++ j :: (F ++ [a])) h.1 h.2.2.1 (by simpa using h.2.2.2)
  have h2 := turnB (B:=a::A) (w:=i) (C:=B++[j]) (D:=C++[b])
    (A:=b::(E++j::(F++a::D))) (h1.valid h.1) (by simp) (by simp)
  have h3 := turnT (A:=a::(A++i::(C++b::B))) (w:=j) (B:=b::E)
    (C:=F++[a]) (D:=D++[i]) (h2.valid (h1.valid h.1)) (by simp) (by simp)
  have h4 := turnB (A:=b::(E++j::(D++i::F))) (w:=a) (B:=[]) (C:=A++i::(C++[b])) (D:=B++[j])
    (h3.valid (h2.valid (h1.valid h.1))) (by simp) (by simp)
  have hv := chain h1 (chain h2 (chain h3 h4))
  exact ⟨_,hv,hv.valid h.1,h.2.1,by simp,by simp⟩

end Hinge

end Prism
end PMix.Fixed
