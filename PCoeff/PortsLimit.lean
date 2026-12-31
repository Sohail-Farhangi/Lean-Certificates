module

public import PCoeff.PortsBranch

/-! # The nonempty suffix keeps the signed shear below the height -/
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

namespace Ports
open Prism
variable {l h : Fin k}

open Barrier
variable {ε : ℝ}

variable (T : Deal p x z i B C ε)

include T

theorem Deal.level (hs : C ≠ []) : ∑ l, z l ≤ height p z i := by
  obtain ⟨o,ho⟩ := terminal_of (T.last.valid.2.2 i).2
  have hn : i ≠ o := by
    rintro rfl
    have hl : R p x i + x i = ∑ l, x l :=
      ho.total T.last.valid.2.1 (fun l ↦ (T.last.valid.2.2 l).2) x
    have ht : L p x i + x i = ∑ l, x l :=
      (show Terminal p.top i from T.last.top).total T.last.valid.1
        (fun l ↦ (T.last.valid.2.2 l).1) x
    have he : R p x i - L p x i = -spanLen C x := T.last.jump x
    have ha : 0 < spanLen C x := by
      rw [span_vector]
      have hh := Edge.cost_nn T.pos C
      exact lt_of_le_of_ne hh (fun h ↦ hs (Edge.cost_zero T.pos h.symm))
    linarith only [hl,ht,he,ha]
  obtain ⟨l,hl⟩ := ho.next T.last.valid.2.1 (fun l ↦ (T.last.valid.2.2 l).2) hn
  have ht : L p z i + z i = ∑ l, z l :=
    (show Terminal p.top i from T.last.top).total T.last.valid.1
      (fun l ↦ (T.last.valid.2.2 l).1) z
  have hh : R p z l = R p z i + z i := hl z
  rw [height_roof,roof]
  linarith only [ht,hh,show 0 ≤ -R p z l from T.room.2 l]

end Ports

end Riding

end Defect

end PMix.Fixed
