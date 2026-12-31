module

public import PCoeff.BarrierCellar

/-! # The forward route staying below the section -/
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


theorem deep_route (Z : Floor W p x z d P) (hd : 0 < d) (hz : 0 ≤ ∑ l, z l)
    (hx : Independent x) (hI : End p i B C)
    (hu : u ∈ Ico 0 (x j)) (hy : y ∈ Ico (R p z j) 0)
    (hh : y + height p z i < 0) :
    P (R p x j+u) y ∈ seek W (-spanLen C x) (height p z i) ↔
      ∃ U, Sail p z j (y+height p z i-R p z j) U j ∧ vector U = vector C := by
  have hh' : y+height p z i ∈ Ico (R p z j) 0 :=
    ⟨hy.1.trans (le_add_of_nonneg_right (Z.high i).le),hh⟩
  obtain ⟨ht,he⟩ := cellar Z hu hh'
  apply bottom_rule Z hd hz hx (spanLen_nonneg _ Z.widths) hu hy hu ht he (vector_grid _)
  · rw [← span_vector]
    ring
  rw [← span_vector,hI.height]
  ring

end Barrier

end Riding

end Defect

end PMix.Fixed
