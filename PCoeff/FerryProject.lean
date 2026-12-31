module

public import PCoeff.FerryEchoes
public import PCoeff.FerrySign

/-! # Each copy survives projection to both strips -/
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


namespace Ferry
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


theorem project (Z : Floor W p x z d P) (h : Walk p J r₀) (hw : Widths J x a₀)
    (Z₁ : Floor W r₀ a₀ (undo J z) d₀ P) (hl : l ∉ itinerary J j)
    (hf : facing p l U) (hg : |p.jump x l| < a₀ j)
    (hg₁ : 4*|p.jump x l| ≤ x l) (hg₂ : 4*|r₀.jump a₀ j| ≤ a₀ j)
    (hs₁ : 4*(N*|s|) ≤ x l) (hs₂ : 4*(N*|s|) ≤ a₀ j)
    (ha : u ∈ lane p x l) (hb : v ∈ lane r₀ a₀ j)
    (hu : u ∉ Gust.lanes W P p x l s t (x l/4) N)
    (hv : v ∉ Gust.lanes W P r₀ a₀ j s t (a₀ j/4) N)
    (hc : Link W P p x z l β r₀ a₀ (undo J z) j γ
      (P (L p x l+u) 0) (P (L r₀ a₀ j+v) 0) r c₁ c₂)
    (hn : M₁ ≤ N) (ha₁ : w₁ ∈ lane p x l) (hb₁ : w₂ ∈ lane r₀ a₀ j)
    (he : w₁-u = M₁*s+j₁*p.jump x l) (he' : w₂-v = M₁*s+j₂*r₀.jump a₀ j) :
    Link W P p x z l β r₀ a₀ (undo J z) j γ
      (P (L p x l+w₁) 0) (P (L r₀ a₀ j+w₂) 0)
      (-(j₁*height p z l)+r+j₂*height r₀ (undo J z) j) c₁ c₂ := by
  obtain ⟨ha',hua⟩ := echoes Z hg₁ hs₁ ha hu hn
  obtain ⟨hb',hvb⟩ := echoes Z₁ hg₂ hs₂ hb hv hn
  exact adjust (j₁:=j₁) (j₂:=j₂) Z h hw Z₁ hl hf hg (situated hg₁ ha) (situated hg₂ hb)
    ha' hb' hua hvb hc (situated hg₁ ha₁) (situated hg₂ hb₁)
    (by linarith only [he]) (by linarith only [he'])

end Ferry
end Riding
end Defect
end PMix.Fixed
