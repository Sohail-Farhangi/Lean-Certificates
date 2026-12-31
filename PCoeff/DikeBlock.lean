module

public import PCoeff.DikeEscape
public import PCoeff.FennelForce

/-! # In a nearly isolated pair every exterior wide interval has small area -/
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

omit [IsFiniteMeasure μ]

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


theorem block (h : Fennel.Setting p x l |s|) (hc : Close p x l m (|s|/16))
    (hn : l ≠ m) (Z : Floor W p x z d P) (hx : Independent x)
    (Z₁ : Floor W r₀ a₀ z₀ d₀ P) (hw : Widths J x a₀) (hJ : Walk p J r₀)
    (hf : facing p l U) (hr : continued r₀ a₀ b)
    (hA : Calibrated Z hm K) (hB : Calibrated Z₁ hm K) (hK : 0 ≤ K)
    (he : error W s t ≤ e) (h₀ : Fennel.rate b*K*e < |s| * height p z l)
    (h₁ : 16*|s| ≤ a₀ j)
    (h₃ : Disjoint (duo p.top x l m) (piece r₀.top a₀ j)) :
    a₀ j*height r₀ z₀ j < 32*K*e := by
  by_contra! h₂
  have hs := h.crop.trans h.whole
  obtain ⟨D,hD,hh,hf'⟩ := Fennel.force h Z hx Z₁ hw hJ hf hr hA hB hK he h₀ h₁ h₂
    (h₃.mono_left (hs.trans subset_union_left)) rfl
  have hI := measurable_selected (hm:=hm) W p x l s t
  have h₄ := hc.escape h.valid h.pos hn (by positivity) hI
    (sdiff_subset.trans hs) hD (h₃.mono_right hh)
  linarith only [hf',h₄]

end Dike
end Riding
end Defect
end PMix.Fixed
