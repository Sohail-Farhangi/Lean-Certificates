module

public import PCoeff.StraitTurns
public import PCoeff.StraitPrice

/-! # Comparing the corrections for a pair of projected flights -/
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


namespace Strait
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


theorem pair
    (hd : Screen p x l I G S) (Z : Floor W p x z d P)
    (h : Walk p J r₀) (hw : Widths J x a₀) (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P)
    (hx : Independent x) (hf : Facing β (L p x l) (R p x l))
    (hl : l ∉ itinerary J j) (hm : Mute x l (r₀.jump a₀ j))
    (hg : 4*|r₀.jump a₀ j| ≤ a₀ j)
    (hA : |p.jump x l| ≤ 2*(share G (strip p x l)-flux I G))
    (hB : 8*share G (strip r₀ a₀ j) ≤ |r₀.jump a₀ j|)
    (hs : 16*|p.jump x l| ≤ |s|) (ht : 16*|r₀.jump a₀ j| ≤ |s|)
    (hu : u ∈ lane p x l) (hv : v ∈ lane r₀ a₀ j)
    (ha : w₁ ∈ lane p x l) (hb : w₂ ∈ lane r₀ a₀ j)
    (he : w₁-u = s+j₁*p.jump x l) (he' : w₂-v = s+j₂*r₀.jump a₀ j)
    (hr : 0 ≤ r) (hr' : 0 ≤ t)
    (hc : Link W P p x z l β r₀ a₀ (undo J z) j γ
      (P (L p x l+u) 0) (P (L r₀ a₀ j+v) 0) r c₁ c₂)
    (hc' : Link W P p x z l β r₀ a₀ (undo J z) j γ
      (P (L p x l+w₁) 0) (P (L r₀ a₀ j+w₂) 0) t c₁ c₂) :
    |s| ≤ 10*((c₁+1)*flux I G) := by
  obtain ⟨a₁,h₁,ha₁⟩ := hd.first Z hx hf
  obtain ⟨a₂,h₂,ha₂⟩ := hd.second Z h hw Z₁ hx hf hl hm hg
  obtain ⟨b₁,h₃,hb₁⟩ := hd.edge Z h hw Z₁ hx hf (situated hd.cut.broad hu)
    (situated hg hv) hr hc
  obtain ⟨b₂,h₄,hb₂⟩ := hd.edge Z h hw Z₁ hx hf (situated hd.cut.broad ha)
    (situated hg hb) hr' hc'
  have h₅ : L p x l+w₁-(L p x l+u) = s+j₁*p.jump x l := by linarith only [he]
  have h₆ : L r₀ a₀ j+w₂-(L r₀ a₀ j+v) = s+j₂*r₀.jump a₀ j := by linarith only [he']
  have h₇ := difference hx h₁ h₂ h₃ h₄ h₅ h₆
  have h₈ := gap hs ht h₅ h₆ (close hu ha) (close hv hb)
    (show |p.jump x l| ≤ 2*|a₁| by linarith only [hA,ha₁])
    (show 8*|a₂| ≤ |r₀.jump a₀ j| by rwa [ha₂])
  rw [← h₇] at h₈
  have hl₁ : 0 ≤ L p x l := position_nonneg _ _ Z.widths
  have hl₂ : 0 ≤ L r₀ a₀ j := position_nonneg _ _ Z₁.widths
  exact Strait.price hd.cut.source (add_nonneg hl₁ (situated hd.cut.broad hu).1)
    (add_nonneg hl₁ (situated hd.cut.broad ha).1) (add_nonneg hl₂ (situated hg hv).1)
    (add_nonneg hl₂ (situated hg hb).1) (by linarith only [close hu ha,hs])
    (by linarith only [close hv hb,ht]) hb₁ hb₂ h₈

end Strait
end Riding
end Defect
end PMix.Fixed
