module

public import PCoeff.MirrorWord

/-! # Reversal preserves the weighted score for either shift sign -/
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


theorem matched (hp : p.Valid) (hx : ∀ i, 0 < x i) (v : Fin k → ℝ) (s : ℝ) :
    good (turn p) x v (-s) = good p x v s := by
  ext t
  simp only [good,Set.mem_ofPred_eq,Edge.first,Edge.last,neg_neg]
  exact ⟨fun h ↦ ⟨h.2.1,h.1,back (valid_turn hp) hx h.2.2⟩,fun h ↦ ⟨h.2.1,h.1,back hp hx h.2.2⟩⟩

theorem neg_pos (L : List (Fin k)) (z : Fin k → ℝ) (i : Fin k) :
    position L (-z) i = -position L z i := by
  simpa using position_smul L (-1) z i

theorem upper (p : Rows (Fin k)) (z : Fin k → ℝ) : Suspend.up (turn p) (-z) = dn p z :=
  funext fun i ↦ neg_pos _ _ i

theorem lower (p : Rows (Fin k)) (z : Fin k → ℝ) : dn (turn p) (-z) = Suspend.up p z := by
  funext i
  rw [dn,neg_pos,neg_neg]; rfl

theorem cost (hp : p.Valid) (hx : ∀ i, 0 < x i) (z v : Fin k → ℝ) (s : ℝ) :
    value (turn p) x (-z) v (-s) = value p x z v s := by
  rw [value,value,matched hp hx,Edge.weight,Edge.weight,upper,lower,add_comm]
  rfl

end Mirror

end Hinge

end Prism
end PMix.Fixed
