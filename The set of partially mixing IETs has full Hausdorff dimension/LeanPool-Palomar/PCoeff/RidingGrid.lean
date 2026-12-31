module

public import PCoeff.RidingPassage
public import PCoeff.ArcOne
public import PCoeff.AbsoluteIndependent
public import PCoeff.AbsoluteGrid

/-! # Recovering lattice vectors from widths -/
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


theorem span_vector (U : List (Fin k)) (x : Fin k → ℝ) :
    spanLen U x = x ⬝ᵥ vector U := by
  change spanLen U x = cost x U
  induction U with
  | nil => simp [spanLen,Edge.cost,dotProduct,vector,Rauzy.visits]
  | cons i U ih =>
    rw [show i::U = [i] ++ U from rfl,spanLen_append,cost_add,ih,cost_one]
    simp [spanLen]

theorem read_grid (hx : Independent x) (ha : Grid a₀) (hb : Grid b₀)
    (he : x ⬝ᵥ a₀ = x ⬝ᵥ b₀) : a₀ = b₀ := by
  apply sub_eq_zero.mp
  by_contra hn
  apply hx _ (ha.sub hb) hn
  rw [dotProduct_sub,he,sub_self]

theorem read_jump (hp : p.Valid) (hx : Independent x)
    (he : spanLen U x = p.jump x ⬝ᵥ vector V) :
    vector U = height p (vector V) := by
  apply read_grid hx (vector_grid _) (grid_height _ (vector_grid _))
  rw [← span_vector,he,Arc.dual hp,dotProduct_comm]

end Riding

end Defect

end PMix.Fixed
