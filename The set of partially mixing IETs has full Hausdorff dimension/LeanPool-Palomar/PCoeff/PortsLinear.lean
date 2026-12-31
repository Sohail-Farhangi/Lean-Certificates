module

public import PCoeff.PortsRows

/-! # Linearity of the displacement operator -/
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

namespace Ports
open Prism
variable {l h : Fin k}


theorem plus (p : Rows (Fin k)) (f g : Fin k → ℝ) :
    height p (f+g) = height p f + height p g := by
  rw [← applied,← applied,← applied,Matrix.add_vecMul]

theorem minus (p : Rows (Fin k)) (f g : Fin k → ℝ) :
    height p (f-g) = height p f - height p g := by
  rw [← applied,← applied,← applied,Matrix.sub_vecMul]

theorem nil (p : Rows (Fin k)) : height p 0 = 0 := by
  rw [← applied,Matrix.zero_vecMul]

theorem last_row (hp : p.Valid) (hi : Terminal p.top i) (ho : Terminal p.bottom o) :
    left p i + point i = right p o + point o := by
  apply read_eq
  intro x
  rw [left,right,dotProduct_add,dotProduct_add,prior_span,prior_span,
    point,point,dotProduct_single_one,dotProduct_single_one]
  exact (hi.total hp.1 (fun l ↦ (hp.2.2 l).1) x).trans
    (ho.total hp.2.1 (fun l ↦ (hp.2.2 l).2) x).symm

theorem last_unique (hi : Terminal B i) (hj : Terminal B j) : i = j := by
  obtain ⟨A,hA⟩ := hi
  obtain ⟨C,hC⟩ := hj
  have he := congrArg List.getLast? (hA.symm.trans hC)
  simpa using he

end Ports

end Riding

end Defect

end PMix.Fixed
