module

public import PCoeff.RiaFactor
public import PCoeff.RiaBack

/-! # A positive continuation compares two earlier bases -/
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


namespace Ria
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


def continued (p : Rows (Fin k)) (x : Fin k → ℝ) (b : ℝ) :=
  ∃ q r M N y Y, Walk p M q ∧ Widths M x y ∧ Walk q N r ∧ Widths N y Y ∧
    uniform (product ℝ N) b

theorem continued.lower (hd : continued r₀ a₀ b)
    (h : Walk p J r₀) (hp : p.Valid) (hw : Widths J x a₀)
    (hG : MeasurableSet G) (hc : Carried p x G G)
    (hj : a₀ j ≤ 2*sizes r₀ a₀ G j)
    (hf : facing p l U) :
    |p.jump x l| ≤ 2*b*b*|p.jump (sizes p x G) l| := by
  obtain ⟨q,r,M,N,y,Y,h₁,h₂,h₃,h₄,h₅⟩ := hd
  have ha := factors h₁ (h.valid hp) h₂ hG (carry h hp hw hc) h₃ h₄ h₅ ⟨j,hj⟩
  have hb := zero_lt_one.trans_le h₅.1
  refine gap_back hp hw.positive (by positivity) hf ?_
  rw [transfer h hp hw hG hc,(h.width_iff.mp hw).2]
  exact back ha J

end Ria
end Riding
end Defect
end PMix.Fixed
