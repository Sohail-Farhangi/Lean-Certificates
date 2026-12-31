module

public import PCoeff.RidingGrid

/-! # Reversing the test from the vertical endpoint -/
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

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}

omit [MeasurableEq X] [IsFiniteMeasure μ]


theorem test (hs : 0 ≤ s) :
    q ∈ seek W (-s) t ↔ W.H.move s (W.V.move t q) = q := by
  rw [seek_iff,max_eq_right (neg_nonpos.mpr hs),neg_zero,W.H.zero,neg_neg,max_eq_left hs]
  rw [← (W.H.move s).injective.eq_iff,← W.H.add,neg_add_cancel,W.H.zero]

theorem climb (Z : Floor W p x z d P) (hv : follows p x V a b) (t : ℝ) :
    P a (Edge.cost (height p z) V + t) = P b t := by
  rw [← Z.up,Z.word hv,Z.up,zero_add]

theorem round (Z : Floor W p x z d P) (hd : 0 < d) (hz : 0 ≤ ∑ l, z l)
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x j))
    (hr : Here p z i r) (ht : Here p z j t) (hs : 0 ≤ s)
    (he : W.V.move K (cell P p x z i u r) = cell P p x z j v t) :
    cell P p x z i u r ∈ seek W (-s) K ↔
      ∃ U, Sail p z j t U i ∧ v+s = spanLen U x + u ∧ t-spanLen U z = r := by
  rw [test hs,he]
  exact passage Z hd hz hs hv hu ht hr

end Riding

end Defect

end PMix.Fixed
