module

public import PCoeff.ReedRead
public import PCoeff.HarborBreak
public import PCoeff.TourExpose

/-! # Lifting a numerical collision to every length vector -/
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


namespace Reed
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

open Chime Mosaic
variable {m₂ m₃ : ℤ}


theorem lift (hp : p.Valid) (hx : Independent x)
    (he : p.jump x j + p.jump x i = p.jump x l) (y : Fin k → ℝ) :
    p.jump y j + p.jump y i = p.jump y l := by
  have ht (n : Fin k) (v : Fin k → ℝ) : v ⬝ᵥ height p (vector [n]) = p.jump v n := by
    rw [dotProduct_comm,← Arc.dual hp]
    simp [vector,dotProduct,Rauzy.visits]
  have hh := Riding.read_grid hx
    ((grid_height p (vector_grid [l])).sub (grid_height p (vector_grid [i])))
    (grid_height p (vector_grid [j]))
    (by rw [dotProduct_sub,ht,ht,ht,← he,add_sub_cancel_right])
  have hy := congrArg (fun w ↦ y ⬝ᵥ w) hh
  change y ⬝ᵥ (height p (vector [l]) - height p (vector [i])) =
    y ⬝ᵥ height p (vector [j]) at hy
  rw [dotProduct_sub,ht,ht,ht] at hy
  linarith only [hy]

theorem shift (hp : p.Valid) (h : Walk p (arrows .top i B.reverse) r₀)
    (hn : B.Nodup) (hi : i ∉ B) (j : Fin k) (y : Fin k → ℝ) :
    let v := product ℝ (arrows .top i B.reverse) *ᵥ y
    r₀.jump y j = p.jump v j + if j ∈ B then p.jump v i else 0 := by
  dsimp only
  have ht := transport_jump h hp y (atom j)
  rw [run_apply .top (by simpa using hi : i ∉ B.reverse) (atom j),
    coef (List.nodup_reverse.mpr hn),dotProduct_add,dot_atom,dot_atom] at ht
  refine ht.symm.trans ?_
  by_cases hj : j ∈ B <;> simp [dot_atom,hj]

end Reed
end Riding
end Defect
end PMix.Fixed
