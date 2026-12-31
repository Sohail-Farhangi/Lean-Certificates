module

public import PCoeff.GlenThrough

/-! # Last visits have outgoing boundary offsets -/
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


theorem depart (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (h : follows p x (l::U) (L p x l+a) (L p x j+v)) (hU : l ∉ U)
    (hj : j ≠ l) (hv : v ∈ Ico 0 (x j)) :
    a ∈ Ico 0 (x l) ∧ a+p.jump x l ∉ Ico 0 (x l) := by
  rw [follows] at h
  have hh : L p x l+a ∈ Ico (L p x l) (L p x l+x l) := h.1
  refine ⟨⟨by linarith only [hh.1],by linarith only [hh.2]⟩,fun ha ↦ ?_⟩
  have he : p.iet x (L p x l+a) ∈ piece p.top x l := by
    rw [hp.iet_apply hx h.1,
      show L p x l+a+(position p.bottom x l-position p.top x l) =
        L p x l+(a+p.jump x l) by unfold L Rows.jump; ring]
    exact cell_piece ha
  cases U with
  | nil =>
    rw [follows] at h
    rw [h.2] at he
    exact hj (piece_unique hx (cell_piece hv) he (hp.2.2 j).1 (hp.2.2 l).1)
  | cons m U =>
    rw [follows] at h
    have hm := piece_unique hx h.2.1 he (hp.2.2 m).1 (hp.2.2 l).1
    exact hU (by simp [hm])

end Glen
end Riding
end Defect
end PMix.Fixed
