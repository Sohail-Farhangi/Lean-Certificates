module

public import PCoeff.DefectMove
public import PCoeff.DefectMarkClash
public import PCoeff.DefectTransport

/-! # The double commutator marker and its uniform cost -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}


namespace Room

def pulse (W : Axes μ) (m : Marks p) (x z : Fin k → ℝ) (g e : ℝ) : Set X :=
  W.V.move (L p z m.l) ⁻¹' (clash W (-e) (-e) ∩
    (second W m x z g ⁻¹' clash W (-e) (-e)))

theorem mark_pulse (W : Axes μ) (m : Marks p) (x z : Fin k → ℝ) (g e : ℝ) :
    Mark W (pulse W m x z g e) 10 := by
  have h := mark_clash W (-e) (-e)
  have h' := ((h.vertical (3*g + reach m z)).parallel (reach m x)).vertical (-(3*g))
  rw [show (10:ℝ) = 4+(4+2) by norm_num]
  exact (h.inter h').vertical _

def Full (p : Rows (Fin k)) (x z : Fin k → ℝ) (P : ℝ → ℝ → X) :=
  ∀ q : X, ∃ i : Fin k, ∃ u ∈ Ico 0 (x i), ∃ y ∈ Ico 0 (roof p z i),
    q = P (L p x i+u) y

end Room

end Defect

end PMix.Fixed
