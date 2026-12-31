module

public import PCoeff.GateMeas

/-! # Measurability for the width and suspension cutoffs -/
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
open Mosaic PMix.Fixed.Prism.Hinge.Thread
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

open Dusk
variable {D b₁ : ℝ}


theorem clean_meas (p : Rows (Fin k)) (w : Fin k) (b δ : ℝ) :
    MeasurableSet {x | CleanWidths p w b δ x} := by
  have hx (m : Fin k) : Measurable (fun x : Fin k → ℝ ↦ x m) := measurable_pi_apply m
  unfold CleanWidths
  simp only [Uncrowded,ofPred_and,ofPred_forall,ofPred_exists]
  refine (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ measurableSet_lt (hx i) (hx w)).inter
    ((MeasurableSet.iInter fun o ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun i ↦
      measurableSet_lt (measurable_const.mul (hx o)) (hx i)).inter
        ((MeasurableSet.iInter fun o ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun i ↦
          MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_).inter
            (MeasurableSet.iUnion fun S ↦ pin_meas w S δ b)))
  exact measurableSet_lt (measurable_const.mul (measurable_const.mul (hx o)))
    (diff p .top i j).continuous_of_finiteDimensional.abs.measurable

end Gate


end Strand

end Hinge

end Prism
end PMix.Fixed
