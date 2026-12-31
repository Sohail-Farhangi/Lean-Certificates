module

public import PCoeff.StrandEnd

/-! # Bottom share of the winning letter outside its top piece -/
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

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}


theorem loss_jump (hj : p.jump x w = -d)
    (hd : 0 ≤ d) (hl : d ≤ x w) :
    share (cell p w x)ᶜ (piece p.bottom x w) = d := by
  let I := Ico (position p.bottom x w) (position p.top x w)
  have he : (cell p w x)ᶜ ∩ piece p.bottom x w = I := by
    ext t
    simp only [I,cell,piece,mem_inter_iff,mem_compl_iff,mem_Ico]
    unfold Rows.jump at hj
    constructor
    · rintro ⟨hn,ha,hb⟩
      exact ⟨ha,lt_of_not_ge fun ht ↦ hn ⟨ht,by linarith⟩⟩
    rintro ⟨ha,hb⟩
    exact ⟨fun h ↦ hb.not_ge h.1,ha,by linarith⟩
  unfold Rows.jump at hj
  rw [share,he,measureReal_def]
  unfold I
  rw [Real.volume_Ico,show position p.top x w - position p.bottom x w = d by linarith,
    ENNReal.toReal_ofReal hd]

end Strand

end Hinge

end Prism
end PMix.Fixed
