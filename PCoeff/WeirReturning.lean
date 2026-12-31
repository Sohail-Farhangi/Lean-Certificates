module

public import PCoeff.WeirSetup
public import PCoeff.WeirSpread

/-! # Every flight to a secure interior target incurs a first charge -/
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


theorem Setup.returning
    (H₁ : Setup Z J r₀ a₀ l j β s N M₁)
    (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P)
    (hu : u ∈ clear W P p x l s t N) (hv : secure W P r₀ a₀ j s t N v)
    (hv' : Wake.room (a₀ j) (2*(N*|s|)) v)
    (hc : BeamAt W P p x z l β r₀ a₀ j u v r c) (hr : 0 ≤ r) : 1 ≤ c := by
  have hn := hc.2.nonneg Z H₁.independent
    (by linarith only [H₁.broad,H₁.pos]) H₁.side hr hc.1
  by_contra! hlt
  obtain ⟨o,b,ho⟩ := unroll Z H₁.walk H₁.widths Z₁ j
  have h₀ := (ho _ (hv.1.mem (by positivity)))
  have he : c = 0 := by
    have h₁ := hc.2
    rw [h₀.2] at h₁
    exact Meter.whole (h₁.read Z (Ferry.base Z (situated H₁.broad hu.1))
      (Ferry.base Z h₀.1)) hn hlt
  subst c
  have hlim := Weir.limit Z H₁.walk H₁.widths Z₁ H₁.broad H₁.independent H₁.independent'
    H₁.side H₁.pos H₁.pos' H₁.free H₁.mute (v-u)
  rcases le_total 0 (s*p.jump x l) with hh|hh
  · exact Weir.spread Z H₁.walk H₁.widths Z₁ H₁.broad H₁.room hu hv hv' hc hr hh H₁.pos
      H₁.width H₁.offset H₁.cover hlim
  exact Weir.spread Z H₁.walk H₁.widths Z₁ H₁.broad (by simpa only [abs_neg] using H₁.room)
    (reflect hu) hv.flip (by simpa only [abs_neg] using hv') hc hr
    (by rw [neg_mul]; exact neg_nonneg.mpr hh) H₁.pos (by simpa only [abs_neg] using H₁.width)
    (by simpa only [abs_neg] using H₁.offset) H₁.cover hlim

end Weir
end Riding
end Defect
end PMix.Fixed
