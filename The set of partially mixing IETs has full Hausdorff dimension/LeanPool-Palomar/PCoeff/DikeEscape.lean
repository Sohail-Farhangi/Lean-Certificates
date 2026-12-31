module

public import PCoeff.DikeWidth

/-! # A pair with a small boundary limits all exterior switches -/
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
variable {m : Fin k} {g e : ℝ}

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


namespace Dike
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

open Strait Alto Prism.Shape Return Thread Mosaic
variable {r₁ : Rows (Fin k)} {M₃ : List (Arrow (Fin k))}

open Ria Fjord

open Weir
variable {ε : ℝ}

open Dell Dune

open Fennel
variable {A₀ B₁ C₁ : Set ℝ}


theorem Close.escape (h : Close p x l m ε)
    (hp : p.Valid) (hx : ∀ i, 0 < x i) (hn : l ≠ m) (he : 0 ≤ ε)
    (hI : MeasurableSet I) (hi : I ⊆ piece p.top x l) (hD : MeasurableSet D)
    (hd : Disjoint (duo p.top x l m) D) :
    flux I (Firth.keep (p.iet x) (ret p x) I D) ≤ ε := by
  have ha := (duo_meas p.bottom x l m).inter (duo_meas p.top x l m).compl
  have hb : volume (duo p.bottom x l m) ≠ ∞ :=
    (measure_union_lt_top measure_Ico_lt_top measure_Ico_lt_top).ne
  refine (spill hp hx hI (hi.trans subset_union_left)
    (hi.trans (piece_subset_base hp.1 (fun o ↦ (hp.2.2 o).1) hx l)) hD hd ha
    (measure_ne_top_of_subset sdiff_subset hb) ?_).trans (h.width hp hx hn he)
  intro a h₀
  by_cases ht : p.iet x a ∈ duo p.top x l m
  · exact Or.inl ht
  exact Or.inr ⟨Dike.carry hp hx h₀,ht⟩

end Dike
end Riding
end Defect
end PMix.Fixed
