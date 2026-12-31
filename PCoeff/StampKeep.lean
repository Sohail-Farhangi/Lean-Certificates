module

public import PCoeff.StampBase

/-! # Base coordinates retained in the common part of two sections -/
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

namespace Stamp


def Keep (G F : Set ℝ) (_p : Rows (Fin k)) (x : Fin k → ℝ) :=
  ∀ a ∈ base x, a ∈ G → a ∈ F

theorem Keep.left (h : Keep G F p x) (hp : p.Valid) (hx : ∀ m, 0 < x m)
    (hu : u ∈ Ico 0 (x i)) (ha : L p x i+u ∈ G) : L p x i+u ∈ F :=
  h _ (piece_subset_base hp.1 (fun j ↦ (hp.2.2 j).1) hx i
    ⟨le_add_of_nonneg_right hu.1,add_lt_add_right hu.2 _⟩) ha

theorem Keep.right (h : Keep G F p x) (hp : p.Valid) (hx : ∀ m, 0 < x m)
    (hu : u ∈ Ico 0 (x i)) (ha : R p x i+u ∈ G) : R p x i+u ∈ F :=
  h _ (piece_subset_base hp.2.1 (fun j ↦ (hp.2.2 j).2) hx i
    ⟨le_add_of_nonneg_right hu.1,add_lt_add_right hu.2 _⟩) ha

end Stamp

end Defect

end PMix.Fixed
