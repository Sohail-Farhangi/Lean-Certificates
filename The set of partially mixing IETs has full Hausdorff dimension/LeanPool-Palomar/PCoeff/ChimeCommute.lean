module

public import PCoeff.ChimeSquare
public import PCoeff.ChimeRotation

/-! # Commutation on clean lanes with the exact vertical correction -/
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


namespace Chime
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ}

open Windward
variable {n₂ : ℤ} {ε : ℝ}

open Gust Meter
variable {s₂ t₂ t₁ : ℝ} {j₁ : ℤ}


theorem commute (Z : Floor W p x z d P) (hx : Independent x)
    (hp : Keel.Facing β (L p x i) (R p x i))
    (hg : 4*|p.jump x i| ≤ x i) (hg' : 0 < |p.jump x i|)
    (hd : 4*|s| ≤ x i) (hf : Grid f) (hs : x ⬝ᵥ f = s)
    (hu : u ∈ lane p x i) (hc : u ∉ lanes W P p x i s t (x i/4) 1)
    (hv : v ∈ lane p x i) (hc' : v ∉ lanes W P p x i s t (x i/4) 1)
    (h : Run W P p x i β u v r c) :
    ∃ w₁ ∈ lane p x i, ∃ w₂ ∈ lane p x i, ∃ j n : ℤ,
      w₁-u = s+j*p.jump x i ∧ w₂-v = s+n*p.jump x i ∧
      Run W P p x i β w₁ w₂ (r+(↑(n-j):ℝ)*height p z i) c ∧
      ∀ w ∈ lane p x i, ∀ t₁, Run W P p x i β w₁ w t₁ c →
        w = w₂ ∧ t₁ = r+(↑(n-j):ℝ)*height p z i := by
  obtain ⟨w₁,h₁,j,hj,h₃,_⟩ := rotation Z hx hp hg hg' hd hf hs hu hc
  obtain ⟨w₂,h₂,n,hn,h₄,_⟩ := rotation Z hx hp hg hg' hd hf hs hv hc'
  have hh := h.square h₃ h₄
  exact ⟨w₁,h₁,w₂,h₂,j,n,hj,hn,hh,fun _ hw _ h' ↦
    Run.unique Z hx (by linarith only [hg,hg']) hp (situated hg hw) (situated hg h₂)
      hw h₂ h' hh⟩

end Chime
end Riding
end Defect
end PMix.Fixed
