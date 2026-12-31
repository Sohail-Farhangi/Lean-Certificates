module

public import PCoeff.BarrierFoot

/-! # Restricting the seam length for the final chart -/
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

namespace Barrier
open Prism.Shape
variable {l h : Fin k}

open Stamp Stamp.Pane
variable {I J : Set (ℝ × ℝ)}


variable {w₀ : List (Arrow (Fin k))}

theorem shrink (Z : Floor W p x (product ℝ w₀ *ᵥ z) d P) (hc : Calibrated Z hm K) (h : Walk p w₀ r₀)
    (hw : Widths w₀ x a₀) (hd : 0 < d) (i : Fin k) :
    ∃ c > 0, ∃ Z' : Floor W r₀ a₀ z c P, Calibrated Z' hm K := by
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ a₀ ⟨i,Finset.mem_univ i⟩
  obtain ⟨o,_,ho⟩ := Finset.exists_min_image Finset.univ (height p (product ℝ w₀ *ᵥ z))
    ⟨i,Finset.mem_univ i⟩
  let c := min d (a₀ j)
  let T : Floor W p x (product ℝ w₀ *ᵥ z) c P :=
    ⟨Fabric.narrow Z.toChart (min_le_left _ _),Z.valid,Z.widths,Z.up,Z.inject⟩
  have ht : Calibrated T hm K := hc
  refine ⟨c,lt_min hd ((h.width_iff.mp hw).1 j),_,calibrate ht h hw ?_
    (Z.high o) (fun n ↦ ho n (Finset.mem_univ _))⟩
  intro n
  exact (min_le_right _ _).trans (hj n (Finset.mem_univ _))

end Barrier

end Riding

end Defect

end PMix.Fixed
