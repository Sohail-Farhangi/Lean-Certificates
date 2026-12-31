module

public import PCoeff.StampKeep

/-! # The old endpoint over a cut proves the new one -/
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

open Prism.Hinge.Strand Prism.Hinge.Thread
variable {l : List (Arrow (Fin k))} {p₁ : Rows (Fin k)}


theorem carried (he : Step p e₀ r₀) (hp : p.Valid) (hw : WidthStep e₀ x a₀)
    (hk : Keep G F r₀ a₀) (hc : Copies p e₀ x a₀ s G)
    (hu : u ∈ Ico 0 (a₀ e₀.loser))
    (hg : position (p.losing e₀.side) x e₀.loser + u ∈ G) :
    position (r₀.losing e₀.side) a₀ e₀.loser + u ∈ F := by
  have ht := he.cuts hp hw
  have ha : position (p.losing e₀.side) x e₀.loser + u + stepShift p e₀ x =
      position (r₀.losing e₀.side) a₀ e₀.loser + u := by
    rw [stepShift,ht.lose_tail,ht.moved,← ht.win_tail]
    ring
  have hm : position (r₀.losing e₀.side) a₀ e₀.loser + u ∈ moved r₀ e₀ a₀ :=
    ⟨le_add_of_nonneg_right hu.1,add_lt_add_right hu.2 _⟩
  apply hk _ (lose_base (he.valid hp) (he.width_iff.mp hw).1 _ _ hm)
  rw [← ha] at hm ⊢
  exact ((hc _ ((moved_iff ht hw he.1).mpr hm)).mp hg).2

end Stamp

end Defect

end PMix.Fixed
