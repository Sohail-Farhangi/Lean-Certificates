module

public import PCoeff.ShapeRay

/-! # Extremality at the end of either row -/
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

namespace Shape
variable {s c : ℝ} {V U : List (Fin k)} {v : Fin k → ℝ}


def turn (p : Rows (Fin k)) : Rows (Fin k) := ⟨p.bottom,p.top⟩

theorem valid_turn (hp : p.Valid) : (turn p).Valid :=
  ⟨hp.2.1,hp.1,fun i ↦ ((hp.2.2 i).symm)⟩

theorem height_turn (p : Rows (Fin k)) (x : Fin k → ℝ) : height (turn p) x = -height p x := by
  funext i
  simp only [Pi.neg_apply,height_eq,Suspend.up,dn,turn]
  ring

theorem ray (hp : p.Valid) (hs : Simple p) (ht : p.top = A ++ [w] ∨ p.bottom = A ++ [w])
    (hz : ∀ j, 0 < height p z j) (hx : ∀ j, 0 ≤ x j)
    (he : height p x = c • height p (Pi.single w 1)) :
    x = c • Pi.single w 1 := by
  rcases ht with ht|ht
  · exact ray_top hp hs ht hz hx he
  have hs' : Simple (turn p) := by
    intro i j h
    apply hs
    intro t
    simpa [height_turn] using h t
  have hz' (i) : 0 < height (turn p) (-z) i := by
    have hh : height p (-z) = -height p z := map_neg (row p) z
    rw [height_turn,hh,neg_neg]
    exact hz _
  apply ray_top (valid_turn hp) hs' (A:=A) ht hz' hx
  simp only [height_turn,he,smul_neg]

end Shape

end Prism
end PMix.Fixed
