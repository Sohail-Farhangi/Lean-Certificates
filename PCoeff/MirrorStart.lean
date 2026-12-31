module

public import PCoeff.MirrorWalk

/-! # Solitary classes are preserved by row interchange -/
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

namespace Mirror
open Shape Thread
variable {e : Arrow (Fin k)} {X y v : Fin k → ℝ} {C : List (Fin k)}


theorem solitary (h : Solitary p) : Solitary (turn p) := by
  intro q hq i j he
  apply h (turn q) (reach hq)
  intro y
  simp only [height_turn,Pi.neg_apply,he]

theorem standard (h : Standard p) : Standard (turn p) := by
  obtain ⟨hp,a,b,A,B,hn,ht,hb⟩ := h
  exact ⟨valid_turn hp,b,a,B,A,Ne.symm hn,hb,ht⟩

theorem vertical (p : Rows (Fin k)) (z : Fin k → ℝ) : height (turn p) (-z) = height p z := by
  rw [height_turn,show height p (-z) = -height p z from map_neg (row p) _,neg_neg]

theorem start (h : Start p) : Start (turn p) := by
  obtain ⟨r,z,hr,hs,h,hz⟩ := h
  exact ⟨_,-z,standard hr,solitary hs,reach h,by rw [vertical]; exact hz⟩

end Mirror

end Hinge

end Prism
end PMix.Fixed
