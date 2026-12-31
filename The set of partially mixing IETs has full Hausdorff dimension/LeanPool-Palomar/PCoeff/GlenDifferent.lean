module

public import PCoeff.GlenCharge
public import PCoeff.EdgeLast
public import PCoeff.EdgeExcursion

/-! # Detection of fresh entries after a different letter -/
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


namespace Glen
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


theorem different (hp : p.Valid) (hx : ∀ i, 0 < x i) (hj : j ≠ i)
    (hv : v ∈ Ico 0 (x i)) (h : follows p x (U++[j]) a (L p x i+v)) :
    v ∈ Fresh (x i) (p.jump x i) := by
  obtain ⟨c,_,hc,he⟩ := Edge.take_last h
  have ha : c ∈ Ico (L p x j) (L p x j+x j) := hc
  rw [hp.iet_apply hx hc] at he
  refine ⟨hv,fun h₀ ↦ ?_⟩
  have hb : L p x i+v ∈ piece p.bottom x i := by
    rw [show L p x i+v = position p.bottom x i+(v-p.jump x i) by
      unfold L Rows.jump; ring]
    exact ⟨le_add_of_nonneg_right h₀.1,add_lt_add_right h₀.2 _⟩
  have hb' : L p x i+v ∈ piece p.bottom x j := by
    change L p x i+v ∈ Ico (position p.bottom x j) (position p.bottom x j+x j)
    unfold L at *
    exact ⟨by linarith only [ha.1,he],by linarith only [ha.2,he]⟩
  exact hj (piece_unique hx hb' hb (hp.2.2 j).2 (hp.2.2 i).2)

end Glen
end Riding
end Defect
end PMix.Fixed
