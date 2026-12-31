module

public import PCoeff.BarrierCellar

/-! # The forward route from an endpoint above the section -/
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

namespace Barrier
open Prism.Shape
variable {l h : Fin k}


def crossVector (p : Rows (Fin k)) (i j : Fin k) :=
  vector (prior j p.bottom) - vector (prior i p.bottom)

theorem cross_apply (p : Rows (Fin k)) (i j : Fin k) (x : Fin k → ℝ) :
    x ⬝ᵥ crossVector p i j = R p x j - R p x i := by
  rw [crossVector,dotProduct_sub,prior_span,prior_span]

theorem upper_route (Z : Floor W p x z d P) (hd : 0 < d) (hz : 0 ≤ ∑ l, z l)
    (hx : Independent x) (hs : 0 ≤ s) (hu : u ∈ Ico 0 (x j)) (hy : y ∈ Ico (R p z j) 0)
    (hi : p.jump x i = -s) (ha : R p x j+u ∈ piece p.top x i)
    (hh : 0 ≤ y + height p z i) :
    P (R p x j+u) y ∈ seek W (-s) (height p z i) ↔
      ∃ U, Sail p z i (y-R p z i) U j ∧ vector U = crossVector p i j := by
  let v := R p x j + u - L p x i
  change R p x j + u ∈ Ico (L p x i) (L p x i + x i) at ha
  have hv : v ∈ Ico 0 (x i) := ⟨sub_nonneg.mpr ha.1,sub_lt_iff_lt_add'.mpr ha.2⟩
  have he : L p z i + (y-R p z i) = y + height p z i := by
    rw [height_roof,roof]
    ring
  have ht : Here p z i (y-R p z i) := by
    rw [Here,he,← height_roof]
    exact ⟨hh,add_lt_of_neg_left _ hy.2⟩
  apply bottom_rule Z hd hz hx hs hu hy hv ht
  · rw [cell,he]
    congr 1
    unfold v
    ring
  · exact (vector_grid _).sub (vector_grid _)
  · change R p x i - L p x i = -s at hi
    rw [cross_apply]
    unfold v
    linarith only [hi]
  rw [cross_apply]
  ring

end Barrier

end Riding

end Defect

end PMix.Fixed
