module

public import PCoeff.WeirReturning

/-! # Counting bad first visits on the way to a secure target -/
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


namespace Weir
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


theorem Setup.switch
    (H₁ : Setup Z J r₀ a₀ l j β s N M₁)
    (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P) (hl : l ∉ itinerary J j)
    (hu : u ∈ clear W P p x l s t N) (hv : secure W P r₀ a₀ j s t N v)
    (hv' : Wake.room (a₀ j) (2*(N*|s|)) v)
    (hd : Cut p x l G S)
    (he : (p.iet x)^[n₀] (L p x l+u) = L r₀ a₀ j+v)
    (ha : ∀ m < n₀, (p.iet x)^[m] (L p x l+u) ∉ p.iet x ⁻¹' I) :
    ∃ r c, 1 ≤ c ∧ BeamAt W P p x z l β r₀ a₀ j u v r c ∧
      c ≤ tally (p.iet x) I (strip p x l \ I) n₀ (L p x l+u) := by
  have hb := Ferry.base Z₁ (hv.1.mem (by positivity))
  obtain ⟨o,b,ho,hl'⟩ := Ferry.earlier Z H₁.walk H₁.widths hl hb
  obtain ⟨r,c,hr,hr',hc,hc'⟩ := count_before Z hd H₁.side (situated H₁.broad hu.1)
    (fun i _ hi ↦ (hi.equal ho Z).1.symm ▸ hl') he ha
  have h₀ : BeamAt W P p x z l β r₀ a₀ j u v r c := ⟨hr',hc⟩
  exact ⟨r,c,H₁.returning Z₁ hu hv hv' h₀ hr,h₀,(le_add_of_nonneg_right
    (waiting_range ..).1).trans hc'⟩

end Weir
end Riding
end Defect
end PMix.Fixed
