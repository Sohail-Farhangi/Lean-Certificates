module

public import PCoeff.MeterWidth
public import PCoeff.MeterMargin

/-! # A common coefficient controls the number of entrances on a successful segment -/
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


namespace Meter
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


theorem common (Z : Floor W p x z d P) (hd : 0 < d) (hx : Independent x)
    (hu : u ∈ Ico 0 (x i)) (hv : v ∈ Ico 0 (x j))
    (hy : y ∈ Ico 0 (height p z i)) (hb : b ∈ Ico 0 (height p z j))
    (he : W.V.move t (P (L p x i+u) y) = P (L p x j+v) b)
    (hp : P (L p x i+u) y ∉ miss W s t)
    (hi : protectedStart x l i u s) (hs : |s| ≤ x l)
    (hf : Grid f) (hs' : x ⬝ᵥ f = s) (hc : Count x l β i j (v-u) c) :
    |c - Keel.sign β*f l| ≤ 2 :=
  margin hx hf hs' hc (Meter.transverse Z hd hu hv hy hb
    ((show W.H.move s _ = W.V.move t _ from not_not.mp hp).trans he) hi hs)

end Meter
end Riding
end Defect
end PMix.Fixed
