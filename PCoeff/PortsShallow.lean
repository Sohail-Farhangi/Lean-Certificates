module

public import PCoeff.PortsCharge

/-! # No deep bottom route on a faithful chart -/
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


theorem back (hI : End p i B C) :
    vector C = height p (0-point i) := by
  apply read_eq
  intro x
  rw [← span_vector,dotProduct_comm x,← Arc.dual hI.valid,dotProduct_sub,dotProduct_zero,
    point,dotProduct_single_one,hI.jump]
  ring

theorem shallow (hf : Faithful p) (hI : End p i B C)
    (hh : Barrier.Bot p z i j C y) : 0 ≤ y + height p z i := by
  by_contra hn
  rw [Barrier.Bot,ite_eq_right hn] at hh
  obtain ⟨U,hU,he⟩ := hh
  obtain ⟨o,ho⟩ := terminal_of (hI.valid.2.2 i).2
  have h : left p j + vector U - left p j = height p (0-point i) := by
    rw [he,back hI]
    abel
  have hv := (charge hI.valid hf ho hU h).1
  norm_num at hv

end Ports

end Riding

end Defect

end PMix.Fixed
