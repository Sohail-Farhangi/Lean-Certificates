module

public import PCoeff.BarrierPortion

/-! # The allowed height set on each top portion -/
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

open Stamp Stamp.Pane
variable {I J : Set (ℝ × ℝ)}


def upperSet (p : Rows (Fin k)) (z : Fin k → ℝ) (i j : Fin k) (C : List (Fin k)) :=
  Ico 0 (L p z i) ∩ {y | route p z i j [] y ∨ (j ∈ C ∧ route p z i i [j] y)}

theorem portion_test (Z : Floor W p x z d P) (hd : 0 < d) (hz : 0 ≤ ∑ l, z l)
    (hx : Independent x) (hI : End p i B C) (hs : 0 < spanLen C x) (hl : spanLen C x ≤ x i)
    (ha : a ∈ piece p.bottom x i) (hb : a ∈ piece p.top x j) (hy : y ∈ Ico 0 (L p z i)) :
    (a-p.jump x i,y) ∈ success W P p x z i C ↔ y ∈ upperSet p z i j C := by
  let u := a - R p x i
  change a ∈ Ico (R p x i) (R p x i + x i) at ha
  have hu : u ∈ Ico 0 (x i) := ⟨sub_nonneg.mpr ha.1,sub_lt_iff_lt_add'.mpr ha.2⟩
  have he : a = R p x i+u := by unfold u; ring
  have he' : a - p.jump x i = L p x i+u := by unfold Rows.jump u L R; ring
  change P (a-p.jump x i) y ∈ seek W _ _ ↔ _
  rw [he',top_test Z hd hz hx hI hs hl hu hy]
  rw [he] at hb
  constructor
  · rintro ⟨l,hk,hr⟩
    obtain rfl := piece_unique Z.widths hb hk (Z.valid.2.2 j).1 (Z.valid.2.2 l).1
    exact ⟨hy,hr⟩
  exact fun hh ↦ ⟨j,hb,hh.2⟩

end Barrier

end Riding

end Defect

end PMix.Fixed
