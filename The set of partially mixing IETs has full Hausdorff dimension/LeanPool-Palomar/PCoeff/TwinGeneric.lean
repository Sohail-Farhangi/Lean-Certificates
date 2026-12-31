module

public import PCoeff.TwinRoom
public import PCoeff.CutGeneric
public import PCoeff.FlowGeneric

/-! # Generic height separation under the paired law and both orientations -/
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

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Defect Peak PMix.Window
variable {π : Equiv.Perm (Fin k)} {T : Shining π} {g : ℝ}


theorem separated_face (β : Bool) (h : Edge.Separated p (height p z)) :
    Edge.Separated (face β p) (height (face β p) (direct β z)) := by
  rw [face_height]
  cases β
  · exact h
  intro U V he
  change height (Shape.turn p) (vector U-vector V) = 0
  rw [height_turn,show height p (vector U-vector V) = 0 from h U V he,neg_zero]

theorem law_separated (K : Return.Cut p E J) (hs : Standard p) :
    ∀ᵐ a ∂pairedLaw p E J, Edge.Separated p (height p a.2) := by
  have hh : ∀ᵐ z ∂rays (total p) (inlet p E), Edge.Separated p (height p z) := by
    simp only [Edge.Separated,ae_all_iff]
    intro A B
    by_cases h : height p (vector A-vector B) = 0
    · exact Eventually.of_forall fun _ _ ↦ h
    filter_upwards [RankBand.ae_dir (total p) (inlet_patch K hs).meas
      (height p (vector A-vector B)) h] with z hz he
    apply False.elim (hz ?_)
    replace he := sub_eq_zero.mpr he
    unfold Edge.cost at he
    rw [← dotProduct_sub,← applied,← dotProduct_mulVec,← vecMul_transpose,
      skew hs.1,vecMul_neg,applied,dotProduct_neg,neg_eq_zero] at he
    exact he
  exact law_abs.ae_le (Measure.quasiMeasurePreserving_snd.ae hh)

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
