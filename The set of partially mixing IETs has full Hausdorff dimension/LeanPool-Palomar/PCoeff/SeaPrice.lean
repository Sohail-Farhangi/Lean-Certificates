module

public import PCoeff.SeaFork
public import PCoeff.SeaPaid
public import PCoeff.SeaFiber

/-! # The area price of an incompletely realized passage -/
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

namespace Sea
variable {D E : Set ℝ} {A : ℝ}


def openLine (p : Rows (Fin k)) (z : Fin k → ℝ) (i j : Fin k)
    (U : List (Fin k)) := {r | reaches p z i j U r ∧ admits p z i j U r}

def closedLine (p : Rows (Fin k)) (z : Fin k → ℝ) (i j : Fin k)
    (U : List (Fin k)) := {r | reaches p z i j U r ∧ ¬ admits p z i j U r}

omit [IsFiniteMeasure μ] in
theorem price (Z : Floor W p x z d P) (hA : Calibrated Z hm A)
    (hd : 0 < d) (hz : 0 ≤ ∑ l, z l) (hx : Independent x) (hs : 0 ≤ s)
    (hD : MeasurableSet D)
    (h : ∀ u ∈ D, u ∈ Ico 0 (x i) ∧ ∃ v ∈ Ico 0 (x j), u+s = spanLen U x + v)
    (t : ℝ) :
    volume.real D * min (volume.real (openLine p z i j U))
      (volume.real (closedLine p z i j U)) ≤ A * error W s t := by
  rw [error,hA _ (measurable W s t)]
  apply le_trans _ (Finset.single_le_sum (fun l _ ↦ measureReal_nonneg)
    (Finset.mem_univ i))
  refine paid (Box.measurable_pull _ (measurable W s t)) (finite_pull _ _) hD
    (le_min measureReal_nonneg measureReal_nonneg) ?_
  intro u hu
  obtain ⟨ha,v,hv,he⟩ := h u hu
  rcases fork Z hd hz hx hs ha hv he t with hl|hl
  · exact (min_le_left ..).trans (fiber Z hm ha fun _ hr ↦ ⟨hr.1.1,hl _ hr.1 hr.2⟩)
  exact (min_le_right ..).trans (fiber Z hm ha fun _ hr ↦ ⟨hr.1.1,hl _ hr.1 hr.2⟩)

end Sea
end Riding
end Defect
end PMix.Fixed
