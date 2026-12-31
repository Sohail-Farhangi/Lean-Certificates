module

public import PCoeff.RidingArrival

/-! # Integral coordinate vectors for open passages -/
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

omit [MeasurableEq X] [IsFiniteMeasure μ]


def prior (i : Fin k) : List (Fin k) → List (Fin k)
  | [] => []
  | j::U => if i=j then [] else j::prior i U

theorem prior_span (U : List (Fin k)) (x : Fin k → ℝ) (i : Fin k) :
    x ⬝ᵥ vector (prior i U) = position U x i := by
  rw [← span_vector]
  induction U with
  | nil => simp [spanLen,prior,position]
  | cons j U ih =>
    by_cases he : i = j
    · simp [prior,position,he,spanLen]
    rw [prior,ite_eq_right he,position,ite_eq_right he,← ih]
    simp [spanLen]

def profile (p : Rows (Fin k)) (i j : Fin k) (V : List (Fin k)) :=
  height p (vector V) - (vector (prior j p.top) - vector (prior i p.top))

theorem profile_grid (p : Rows (Fin k)) (i j : Fin k) (V : List (Fin k)) :
    Grid (profile p i j V) :=
  (grid_height _ (vector_grid _)).sub ((vector_grid _).sub (vector_grid _))

theorem profile_apply (hp : p.Valid) (i j : Fin k) (V : List (Fin k)) (x : Fin k → ℝ) :
    x ⬝ᵥ profile p i j V =
      p.jump x ⬝ᵥ vector V - (L p x j - L p x i) := by
  rw [profile,dotProduct_sub,dotProduct_sub,prior_span,prior_span,Arc.dual hp,
    dotProduct_comm x]

theorem profile_time (hp : p.Valid) (i j : Fin k) (V : List (Fin k)) (z : Fin k → ℝ) :
    z ⬝ᵥ profile p i j V =
      -Edge.cost (height p z) V - (L p z j - L p z i) := by
  rw [profile_apply hp,Edge.cost,height_jump,neg_dotProduct,neg_neg]

end Riding

end Defect

end PMix.Fixed
