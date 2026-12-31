module

public import PCoeff.WeirBlock

/-! # Parameters for the projected flights -/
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


namespace Dune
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


def span (k N : ℕ) := (2*k+64)*N

theorem enough (k : ℕ) (hg : |g| ≤ N*|s|) : 64*|g| ≤ span k N*|s| := by
  have h : (64:ℝ)*N ≤ span k N := by
    unfold span
    push_cast
    linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (Nat.cast_nonneg (α:=ℝ) N)]
  linarith only [mul_le_mul_of_nonneg_right h (abs_nonneg s),hg]

omit [MeasurableEq X] in
theorem setup (Z : Floor W p x z d P)
    (h : Walk p J r₀) (hw : Widths J x a₀)
    (hf : Traverse.Bank.facing p l U)
    (hx : Independent x) (hy : Independent a₀)
    (hp : 0 < |p.jump x l|) (hp' : 0 < |r₀.jump a₀ j|)
    (hF : Bower.FreePair |p.jump x l| |r₀.jump a₀ j|)
    (hg : |p.jump x l| ≤ N*|s|)
    (hb : 16*(span k N*|s|) ≤ x l) (hb' : 16*(span k N*|s|) ≤ a₀ j) :
    ∃ β, Setup Z J r₀ a₀ l j β s (span k N) N := by
  obtain ⟨β,hβ⟩ := Sound.direction (L p x l) (R p x l)
  have h₀ := enough k hg
  have hh : |p.jump x l| < a₀ j := by linarith only [h₀,hb',hp]
  have hc : (k*(0+2)+2)*N ≤ span k N := Nat.mul_le_mul_right _ (by omega)
  exact ⟨β,h,hw,(Ferry.orthogonal h Z.valid hw hf hh).1,by linarith only [h₀,hb,hp],
    by linarith only [h₀,hb,hp],hp,hp',hF,hg,hc,h₀,hx,hy,hβ⟩

end Dune
end Riding
end Defect
end PMix.Fixed
