module

public import PCoeff.SoundSetting
public import PCoeff.AltoPair

/-! # The incompatibility at the first of the two cuts -/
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

theorem pair [StandardBorelSpace X] [IsProbabilityMeasure μ]
    (Z : Floor W p x z d P) (hd : 0 < d) (hc : Calibrated Z hm K) (hk : 0 < K)
    (h : Walk p J r₀) (hw : Widths J x a₀) (hn : l ∉ itinerary J j)
    (h₁ : Ready p x z f s u K l)
    (h₂ : Ready r₀ a₀ (undo J z) (undo J f) s u K j)
    (hf : ∃ U, Traverse.Bank.facing p l U) (hk' : k < N)
    (hF : Bower.FreePair |p.jump x l| |r₀.jump a₀ j|)
    (hg : |p.jump x l| ≤ N*|s|) (hg' : |r₀.jump a₀ j| ≤ N*|s|)
    (hb : 16*need N*|s| ≤ x l) (hb' : 16*need N*|s| ≤ a₀ j)
    (hs : p.jump x ⬝ᵥ f = s) (ht : 0 < t) (hE : error W s t ≤ u) (hu : u ≤ 1/40)
    (ha : 7680*K*reach k N*u ≤ x l*height p z l)
    (ha' : 7680*K*reach k N*u ≤ a₀ j*height r₀ (undo J z) j) : False := by
  have Z' : Floor W p x (product ℝ J *ᵥ undo J z) d P := by rw [cancel h]; exact Z
  have hc' : Calibrated Z' hm K := by
    revert Z'
    rw [cancel h]
    intro Z'
    exact hc
  obtain ⟨c,hc₀,Z₀,hc₁⟩ := Barrier.shrink Z' hc' h hw hd j
  have he := transport_jump h Z.valid a₀ (undo J f)
  rw [← (h.width_iff.mp hw).2,cancel h,Arc.dual (h.valid Z.valid),dotProduct_comm _ a₀] at he
  have hs' : x ⬝ᵥ height p f = s := by rwa [Arc.dual Z.valid,dotProduct_comm _ x] at hs
  obtain ⟨β,γ,H⟩ := setting Z h hw hn h₁ h₂ hf hk' hF hg hg' hb hb'
  exact H.impossible Z₀ hd hc₀ hc hc₁ hk h₁ hs' h₂ (he.symm.trans hs) ht hE hu ha ha'

end Sound
end Riding
end Defect
end PMix.Fixed
