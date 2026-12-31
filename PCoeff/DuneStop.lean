module

public import PCoeff.DuneTarget

/-! # A broad column excludes every later broad disjoint target -/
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


def weight (b K : ℝ) (N : ℕ) := (2*b*b+65)*(8*K*N)

theorem stop
    (H₁ : Setup Z J r₀ a₀ l j β s N M₁)
    (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P) (hl : l ∉ itinerary J j)
    (hc : continued r₀ a₀ b) (hf : facing p l U)
    (hA : Calibrated Z hm K) (hB : Calibrated Z₁ hm K) (hK : 0 ≤ K)
    (he : error W s t ≤ e)
    (hh : weight b K N * e ≤ x l*height p z l)
    (hb : 16*(N*|s|) ≤ a₀ j) (hh' : 32*K*N*e ≤ a₀ j*height r₀ (undo J z) j) : False := by
  have hpos := H₁.pos.trans_le H₁.offset
  obtain ⟨D,hD,hD',hs,hw⟩ := target Z₁ hB hK he hpos hb hh'
  have h := (Strait.patch_miss (hm:=hm) (W:=W) p x l s t N).trans
    (Ferry.bill Z hA hK H₁.broad H₁.pos H₁.room he)
  let v := volume.real (strip p x l \ Strait.patch W P p x l s t N)
  have h₀ : (2*b*b+65)*v ≤ |p.jump x l| := by
    have hx := mul_pos (Z.widths l) (Z.high l)
    have hn : 0 ≤ 2*b*b := by nlinarith only [sq_nonneg b]
    refine (mul_le_mul_of_nonneg_left h (by linarith only [hn])).trans ?_
    rw [Ferry.price,← mul_div_assoc,div_le_iff₀ hx]
    unfold weight at hh
    linarith only [mul_le_mul_of_nonneg_right hh H₁.pos.le]
  have hv : 0 ≤ v := measureReal_nonneg
  exact H₁.block Z₁ hl hm hc hf
    (show 64*v ≤ |p.jump x l| by
      linarith only [h₀,hv,mul_nonneg (sq_nonneg b) hv])
    (show 2*b*b*v < |p.jump x l| by
      rcases hv.eq_or_lt with hv|hv
      · rw [← hv,mul_zero]; exact H₁.pos
      linarith only [h₀,hv]) hD hD' hs hw

end Dune
end Riding
end Defect
end PMix.Fixed
