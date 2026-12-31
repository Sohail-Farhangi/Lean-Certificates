module

public import PCoeff.StrandEvent
public import PCoeff.StrandVisit
public import PCoeff.TwinGauge

/-! # Cost of all visits to a specified terminal candidate -/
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

open Return
variable {E J : List (Arrow (Fin k))} {H : Block p E J 1}


open Dock PMix.Marker Radial
variable {δ : ℝ}

def visits (p q : Rows (Fin k)) (E J : List (Arrow (Fin k))) (w : Fin k) (u δ : ℝ) :=
  ⋃ D : Port p E J q, D.event (targets q w u δ)

def costCell (q : Rows (Fin k)) (w : Fin k) (u δ : ℝ) :=
  volume (region q (targets q w u δ) (readWidth w))

theorem visit_bound (D : Cut p E J) (hs : Standard p) (hc : Clean (E++J)) (hr : Reach p q) :
    normalizer p E J * pairedLaw p E J (visits p q E J w u δ) ≤ costCell q w u δ := by
  rw [costCell,kac D hs hc hr (event q w u δ) (read_gauge ..)]
  exact mul_le_mul_of_nonneg_left (measure_iUnion_le _) bot_le

end Strand

end Hinge

end Prism
end PMix.Fixed
