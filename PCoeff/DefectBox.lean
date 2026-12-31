module

public import PCoeff.DefectCount
public import PCoeff.EdgeStrict

/-! # Local flat rectangles and their area comparisons -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Sectors
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]
  {μ : Measure X} [IsFiniteMeasure μ] {s t x y K u : ℝ} {E F G : Set X}

variable (W : Axes μ)


/-- The local coordinates only need upper and lower area inequalities. -/
structure Box (W : Axes μ) where
  a : ℝ
  b : ℝ
  ha : 0 < a
  hb : 0 < b
  put : ℝ × ℝ → X
  m : Measurable put
  hor : ∀ {x y s : ℝ}, x ∈ Ico 0 a → x+s ∈ Ico 0 a → y ∈ Ico 0 b →
    W.H.move s (put (x,y)) = put (x+s,y)
  ver : ∀ {x y t : ℝ}, x ∈ Ico 0 a → y ∈ Ico 0 b → y+t ∈ Ico 0 b →
    W.V.move t (put (x,y)) = put (x,y+t)

namespace Box
variable {W} (B : Box W)

def pane := Ico 0 B.a ×ˢ Ico 0 B.b

def pull (E : Set X) := B.pane ∩ (B.put ⁻¹' E)

def Lower (K : ℝ) := ∀ E, MeasurableSet E → volume.real (B.pull E) ≤ K * μ.real E

omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem measurable_pull (he : MeasurableSet E) : MeasurableSet (B.pull E) :=
  (measurableSet_Ico.prod measurableSet_Ico).inter (he.preimage B.m)

end Box

end Defect

end PMix.Fixed
