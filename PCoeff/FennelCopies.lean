module

public import PCoeff.FennelBand

/-! # Placing a full comparison window on one of two consecutive copies -/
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


namespace Fennel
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


def ready (p : Rows (Fin k)) (x : Fin k → ℝ) (l : Fin k) (d a : ℝ) :=
  a ∈ Dune.middle (L p x l) (x l) d ∧ Ico (a-d) (a+d) ⊆ band p x l d

theorem Setting.copies (h : Fennel.Setting p x l d) (ha : a ∈ Dell.rim p x l) :
    ready p x l d a ∨ ready p x l d (p.iet x a) := by
  rcases lt_or_ge a (L p x l+x l-2*d) with hb|hb
  · refine Or.inl ⟨⟨?_,hb⟩,Ico_subset_Ico ?_ ?_⟩ <;>
      linarith only [h.upper,h.lower,h.positive,h.end_eq,h.sign,ha.1,hb]
  rw [h.shift (h.crop ha)]
  refine Or.inr ⟨⟨?_,?_⟩,Ico_subset_Ico ?_ ?_⟩ <;>
    linarith only [h.upper,h.lower,h.positive,h.end_eq,h.sign,ha.1,ha.2,hb]

theorem Setting.back (h : Fennel.Setting p x l d) (ha : a ∈ band p x l d)
    (ha' : a ∉ Dell.rim p x l) :
    a+|p.jump x l| ∈ Dell.rim p x l ∧ p.iet x (a+|p.jump x l|) = a := by
  have hh : a < R p x l+x l := lt_of_not_ge (fun h₀ ↦ ha' ⟨h₀,ha.2⟩)
  have hs : a+|p.jump x l| ∈ Dell.rim p x l :=
    ⟨by linarith only [ha.1,h.lower,h.positive],by linarith only [hh,h.end_eq,h.sign]⟩
  exact ⟨hs,by rw [h.shift (h.crop hs),add_sub_cancel_right]⟩

end Fennel
end Riding
end Defect
end PMix.Fixed
