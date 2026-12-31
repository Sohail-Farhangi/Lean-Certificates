module

public import PCoeff.FordMeas
public import PCoeff.FordLand

/-! # The total width of arbitrarily many first-arrival paths -/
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


namespace Ford
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}

open Jet PathCost
variable {β : Bool} {o₀ : Fin k} {s₁ b₁ c₁ b₂ c₂ : ℝ}

open Prism RankBand.Harbor RankBand.Harbor.Flint Prism.Hinge.Strand.Gate Traverse.Region Matrix
variable {n₁ : ℕ} {M₀ : List (Arrow (Fin k))}

open Windward Gust
variable {n₂ : ℤ} {ε : ℝ}

open Glen
variable {D : Set ℝ} {m₂ : ℕ}


theorem lane_meas (hG : MeasurableSet G) (hD : MeasurableSet D)
    (p : Rows (Fin k)) (x : Fin k → ℝ) (l : Fin k) (c : ℝ) (U : List (Fin k)) :
    MeasurableSet (lane p x l D c G U) :=
  hG.inter (First.meas hD p x l U measurable_id'
    (measurable_const.add (measurable_id'.add_const _)))

theorem land_meas (hG : MeasurableSet G) (hD : MeasurableSet D)
    (p : Rows (Fin k)) (x : Fin k → ℝ) (l : Fin k) (c : ℝ) :
    MeasurableSet (land p x l D c G) :=
  MeasurableSet.iUnion fun U ↦ (lane_meas hG hD p x l c U).preimage
    (measurable_id'.add_const _)

open scoped Function

theorem land_le (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hG : MeasurableSet G) (hD : MeasurableSet D) (l : Fin k) (c : ℝ) :
    volume (land p x l D c G) ≤ volume G := by
  have hd : Pairwise (Disjoint on lane p x l D c G) := by
    intro U V h
    refine Set.disjoint_left.mpr ?_
    intro v hv hw
    have h₁ : First p x D l U v _ := hv.2
    have h₂ : First p x D l V v _ := hw.2
    exact h (h₁.unique h₂ hp hx)
  rw [land]
  refine (measure_iUnion_le _).trans ?_
  simp only [measure_preimage_add_right]
  rw [← measure_iUnion hd (lane_meas hG hD p x l c)]
  exact measure_mono (iUnion_subset fun _ ↦ inter_subset_left)

end Ford
end Riding
end Defect
end PMix.Fixed
