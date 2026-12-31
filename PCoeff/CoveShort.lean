module

public import PCoeff.CoveTerminal
public import PCoeff.CoveBroad

/-! # A short nearly vanishing positive sum for any two broad columns -/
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

namespace Sea
variable {D E : Set ℝ} {A : ℝ}

open Ports Prism Prism.Hinge.Strand.Cord
variable {l h : Fin k} {B₁ B₂ : List (Fin k)}

namespace Cove
variable {τ ρ : ℝ} {W D₁ D₂ : List (Fin k)} {d₀ : Fin k → Fin k → Prop}

open RankBand.Tide.Back


theorem short_sum (hk : 3 ≤ k) (hp : p.Valid) (hs : Solitary p) (hf : Uniform p x z s u)
    (hx : ∀ m, 0 ≤ x m) (hc : z ∈ cone p) (ha : ∀ m, 0 < height p z m)
    (h₀ : 0 ≤ ∑ m, z m) (hτ : 0 ≤ τ) (hb : Broad x s u τ i j)
    (he : Edges p z i j τ) :
    ∃ W : List (Fin k), W ≠ [] ∧ W.length ≤ 2*k ∧ |spanLen W z| ≤ τ := by
  by_contra! hz
  have h : Apart z τ := hz
  have deny {i j : Fin k} (hw : Broad x s u τ i j) (hr : Edges p z i j τ)
      (ht : First p.top j) (hl : First p.bottom i) : False := by
    have hn := hl.notLast hp.2.1 (hp.2.2 j).2 hw.different
    obtain ⟨U,V,B,H⟩ := rails hp hl ht (hr.terminal hp hc h₀ hτ h hn) hw.different
    exact H.obstruct hk hs hf (hw.wide H hx) hx hc h₀ hτ h
  rcases h.opposite hp hc ha he.top he.bottom with ⟨ht,hl⟩|⟨ht,hl⟩
  · exact deny hb he ht hl
  exact deny hb.swap he.swap ht hl

end Cove

end Sea
end Riding
end Defect
end PMix.Fixed
