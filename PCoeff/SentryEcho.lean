module

public import PCoeff.SentryMark

/-! # Testing a second comparison anywhere on a vertical orbit -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Sectors
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]
  {μ : Measure X} [IsFiniteMeasure μ] {s t x y K u : ℝ} {E F G : Set X}

variable {W : Axes μ} {d M a b η : ℝ}

variable {R L : ℝ}


namespace Sentry
variable {p : X} {g h : ℝ}


variable {r : ℝ}

omit [IsFiniteMeasure μ] [MeasurableEq X] in
theorem echo (hp : p ∉ miss W s t) (ha : W.V.move r p ∉ miss W s t)
    (hb : W.V.move (r+h) p ∉ miss W s t) :
    W.V.move r (W.H.move s p) ∈ miss W g h ↔ W.V.move r p ∈ miss W g h := by
  rw [show W.H.move s p = W.V.move t p from not_not.mp hp,
    ← W.V.add,add_comm t r,W.V.add]
  have ha' : W.H.move s (W.V.move r p) = W.V.move t (W.V.move r p) := not_not.mp ha
  rw [← ha']
  apply Beam.same
  have hb' : W.H.move s (W.V.move (r+h) p) = W.V.move t (W.V.move (r+h) p) := not_not.mp hb
  apply not_not.mpr
  show W.V.move h (W.H.move s _) = W.H.move s _
  rw [ha',← W.V.add r h,hb',← W.V.add,← W.V.add,← W.V.add]
  ring_nf

end Sentry
end Defect
end PMix.Fixed
