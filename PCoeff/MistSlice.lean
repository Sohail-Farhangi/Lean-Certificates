module

public import PCoeff.StrandMove

/-! # A partial prefix of a labelled piece -/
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


def frontPart (A : List (Fin k)) (x : Fin k → ℝ) (i : Fin k) (d : ℝ) :=
  piece A x i ∩ Iio (position A x i+d)

def headMass (G : Set ℝ) (A : List (Fin k)) (x : Fin k → ℝ) (i : Fin k) (d : ℝ) :=
  share G (frontPart A x i d)

theorem headMass_eq (A : List (Fin k)) (x : Fin k → ℝ) (i : Fin k) (d : ℝ) (G : Set ℝ) :
    headMass G A x i d = share G (Ico (position A x i) (position A x i + min (x i) d)) := by
  unfold headMass frontPart piece
  rw [add_min]
  congr 1
  ext
  simp only [mem_inter_iff,mem_Ico,mem_Iio,lt_min_iff,and_assoc]

theorem left_congr (h : ∀ t ∈ piece A x i, t ∈ G ↔ t ∈ F) (d : ℝ) :
    headMass G A x i d = headMass F A x i d :=
  share_congr fun t ht ↦ h t ht.1

theorem front_meas (A : List (Fin k)) (x : Fin k → ℝ) (i : Fin k) (d : ℝ) :
    MeasurableSet (frontPart A x i d) := measurableSet_Ico.inter measurableSet_Iio

end Strand

end Hinge

end Prism
end PMix.Fixed
