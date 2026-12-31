module

public import PCoeff.ChimeUnique
public import PCoeff.PathCrossing

/-! # The two crossings of a single exterior interval -/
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


theorem across (Z : Floor W p x z d P) (hg : |p.jump x i| ≤ x i)
    (hp : Keel.Facing β (L p x i) (R p x i))
    (hne : j ≠ i)
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x j))
    (hw : w₁ ∈ Ico 0 (x i))
    (h₁ : R p x i+u = L p x j+v) (h₂ : R p x j+v = L p x i+w₁) :
    Run W P p x i β u w₁ (height p z i + height p z j) 1 := by
  constructor
  · rw [W.V.add,Z.up,zero_add,height_roof p z i,← add_zero (roof p z i),Z.over i u hu 0,
      h₁,Z.up,zero_add,height_roof,← add_zero (roof p z j),Z.over j v hv 0,h₂]
  have h := (PathCost.crossing Z.valid Z.widths hg hp hu hv h₁).join
    (PathCost.crossing Z.valid Z.widths hg hp hv hw h₂)
  rwa [show v-u+(w₁-v) = w₁-u by ring,show enter i i j + enter i j i = 1 by
    simp [enter,hne]] at h

end Chime
end Riding
end Defect
end PMix.Fixed
