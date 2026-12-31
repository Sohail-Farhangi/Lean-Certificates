module

public import PCoeff.SoundSize

/-! # Fitting the two-column obstruction to the selected scale -/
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


namespace Sound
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


theorem setting (Z : Floor W p x z d P)
    (h : Walk p J r₀) (hw : Widths J x a₀) (hn : l ∉ itinerary J j)
    (h₁ : Ready p x z f s u K l)
    (h₂ : Ready r₀ a₀ (undo J z) (undo J f) s u K j)
    (hf : ∃ U, Traverse.Bank.facing p l U) (hk' : k < N)
    (hF : Bower.FreePair |p.jump x l| |r₀.jump a₀ j|)
    (hg : |p.jump x l| ≤ N*|s|) (hg' : |r₀.jump a₀ j| ≤ N*|s|)
    (hb : 16*need N*|s| ≤ x l) (hb' : 16*need N*|s| ≤ a₀ j) :
    ∃ β γ, Setting Z J r₀ a₀ l j β γ s (reach k N) N := by
  obtain ⟨β,hβ⟩ := direction (L p x l) (R p x l)
  obtain ⟨γ,hγ⟩ := direction (L r₀ a₀ j) (R r₀ a₀ j)
  have h₀ := long_enough k hg
  have h₀' := fits hk' hb'
  have hh : |p.jump x l| < a₀ j := by linarith only [h₀,h₀',h₁.pos]
  have hc : (k*(0+2)+2)*N ≤ reach k N := Nat.mul_le_mul_right _ (by omega)
  exact ⟨β,γ,h,hw,hn,hf,hh,h₁.gap,h₂.gap,fits hk' hb,h₀',h₁.pos,h₂.pos,hF,hg,hc,
    h₀,long_enough k hg',h₁.independent,h₂.independent,hβ,hγ⟩

end Sound
end Riding
end Defect
end PMix.Fixed
