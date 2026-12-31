module

public import PCoeff.BarrierAreas

/-! # An exact local formula for primitive agreement -/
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

omit [IsFiniteMeasure μ]

namespace Barrier
open Prism.Shape
variable {l h : Fin k}

open Stamp Stamp.Pane
variable {I J : Set (ℝ × ℝ)}


def tableScore (p : Rows (Fin k)) (x z : Fin k → ℝ) (i : Fin k) (C : List (Fin k)) :=
  (∑ j, share (piece p.bottom x i) (piece p.top x j) * volume.real (upperSet p z i j C)) +
    (∑ j, share (piece p.top x i) (piece p.bottom x j) * volume.real (lowerSet p z i j C))

theorem local_table (Z : Floor W p x z d P) (hd : 0 < d) (hz : 0 ≤ ∑ l, z l)
    (hx : Independent x) (hI : End p i B C) (hs : 0 < spanLen C x) (hl : spanLen C x ≤ x i)
    (ho : Seen P (seek W (-spanLen C x) (height p z i)) (piece p.top x i) p x z)
    (hc : Calibrated Z hm K) :
    K * μ.real (seek W (-spanLen C x) (height p z i)) = tableScore p x z i C := by
  let E := seek W (-spanLen C x) (height p z i)
  have hE : MeasurableSet E := seek_meas W _ _
  rw [hc E hE]
  simp only [read_eq,split_read Z hm hE,Finset.sum_add_distrib]
  rw [only_cap Z ho,arrival_sum Z.valid Z.widths (hE.preimage hm)]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl (fun j _ ↦ portion_area Z hd hz hx hI hs hl j))
    (Finset.sum_congr rfl (fun j _ ↦ foot_area Z hd hz hx hI ho j))

end Barrier

end Riding

end Defect

end PMix.Fixed
