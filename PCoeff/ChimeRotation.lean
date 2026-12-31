module

public import PCoeff.ChimeWrap
public import PCoeff.ChimeRealize
public import PCoeff.ChimeUnique

/-! # At the prescribed count the strip map agrees with a circle rotation -/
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


theorem rotation (Z : Floor W p x z d P) (hx : Independent x)
    (hp : Keel.Facing β (L p x i) (R p x i))
    (hg : 4*|p.jump x i| ≤ x i) (hg' : 0 < |p.jump x i|)
    (hd : 4*|s| ≤ x i) (hf : Grid f) (hs : x ⬝ᵥ f = s)
    (hu : u ∈ lane p x i) (hc : u ∉ lanes W P p x i s t (x i/4) 1) :
    ∃ v ∈ lane p x i, ∃ j : ℤ, v-u = s+j*p.jump x i ∧
      Run W P p x i β u v (t+j*height p z i) (Keel.sign β*f i) ∧
      ∀ w ∈ lane p x i, ∀ r, Run W P p x i β u w r (Keel.sign β*f i) →
        w = v ∧ r = t+j*height p z i := by
  obtain ⟨v,hv,j,he⟩ := wrap hg' (x i/4) s u
  have h₁ : v ∈ lane p x i := hv
  have h₂ := Chime.realize Z hg hd hf hs hu hc (situated hg h₁) he β
  exact ⟨v,h₁,j,he,h₂,fun _ hw _ h ↦
    Run.unique Z hx (by linarith only [hg,hg']) hp (situated hg hw) (situated hg h₁) hw h₁ h h₂⟩

end Chime
end Riding
end Defect
end PMix.Fixed
