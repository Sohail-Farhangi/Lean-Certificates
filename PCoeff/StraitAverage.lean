module

public import PCoeff.StraitTally

/-! # The average count on the cut is bounded by the exceptional width -/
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


namespace Strait
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open PathCost Traverse.Region
variable {n₀ m₀ : ℕ} {c₀ r₁ r₂ : ℝ}

open Meter

open Patrol Matrix
variable {J : List (Arrow (Fin k))}

open Glen

variable {q₁ q₂ q₃ q₄ : X} {γ : Bool} {d₀ : ℝ}

variable {j₁ j₂ : ℤ} {s₂ t₁ t₂ : ℝ}

open Traverse.Bank Chime

open Prism.Hinge.Strand.Gate.Bay
variable {a₁ a₂ δ : ℝ} {j₃ j₄ : ℤ}

open Ferry
variable {a₃ a₄ : ℝ} {n₁ n₂ n₃ : ℕ}

variable {S D I B₀ : Set ℝ} {L₀ : List (Fin k)}

variable {T Y : ℝ → ℝ}

open Firth
variable {E : Set ℝ} {s₃ c₃ a₅ : ℝ}

variable {ν : Measure ℝ} [IsFiniteMeasure ν]


theorem tally_int (hT : MeasurePreserving T ν ν) (hI : MeasurableSet I)
    (hE : MeasurableSet E) (n : ℕ) : Integrable (tally T I E n) ν := by
  induction n with
  | zero => exact integrable_const 0
  | succ n ih =>
    exact hT.integrable_comp_of_integrable (((integrable_const (1:ℝ)).indicator hE).add
      (ih.indicator hI.compl))

theorem average (hT : MeasurePreserving T ν ν) (hI : MeasurableSet I)
    (hE : MeasurableSet E) (n : ℕ) :
    (∫ a in I, tally T I E n a ∂ν) ≤ ν.real E := by
  have hi := tally_int hT hI hE n
  have hj := (integrable_const (μ:=ν) (1:ℝ)).indicator hE
  have ha := integral_mono hi (tally_int hT hI hE (n+1))
    (show tally T I E n ≤ tally T I E (n+1) from fun a ↦ taller T I E a (Nat.le_succ _))
  let F := E.indicator (fun _ ↦ (1:ℝ)) + Iᶜ.indicator (tally T I E n)
  have hb : (∫ a, tally T I E (n+1) a ∂ν) = ∫ a, F a ∂ν := by
    have hm : Integrable F ν := hj.add (hi.indicator hI.compl)
    exact (integral_map hT.measurable.aemeasurable
      (hT.map_eq.symm ▸ hm.aestronglyMeasurable : AEStronglyMeasurable F (ν.map T))).symm.trans
        (by rw [hT.map_eq])
  rw [hb] at ha
  simp only [F,Pi.add_apply] at ha
  rw [integral_add hj (hi.indicator hI.compl),show (∫ a, E.indicator (fun _ ↦ (1:ℝ)) a ∂ν) = ν.real E from integral_indicator_one hE,
    integral_indicator hI.compl,← integral_add_compl hI hi] at ha
  exact le_of_add_le_add_right ha

end Strait
end Riding
end Defect
end PMix.Fixed
