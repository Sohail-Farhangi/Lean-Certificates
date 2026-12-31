module

public import PCoeff.BarrierSplit

/-! # Factoring the lower strip area -/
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


def lowerSet (p : Rows (Fin k)) (z : Fin k → ℝ) (i j : Fin k) (C : List (Fin k)) :=
  Ico (R p z j) 0 ∩ {y | Bot p z i j C y}

def success (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x z : Fin k → ℝ)
    (i : Fin k) (C : List (Fin k)) :=
  Function.uncurry P ⁻¹' seek W (-spanLen C x) (height p z i)

theorem foot_area (Z : Floor W p x z d P) (hd : 0 < d) (hz : 0 ≤ ∑ l, z l)
    (hx : Independent x) (hI : End p i B C)
    (ho : Seen P (seek W (-spanLen C x) (height p z i)) (piece p.top x i) p x z) (j : Fin k) :
    volume.real (foot p x z j ∩ success W P p x z i C) =
      share (piece p.top x i) (piece p.bottom x j) * volume.real (lowerSet p z i j C) := by
  rw [share,← measureReal_prod_prod,← Measure.volume_eq_prod]
  congr 1
  ext ⟨a,y⟩
  change ((a ∈ piece p.bottom x j ∧ y ∈ Ico (R p z j) 0) ∧
    P a y ∈ seek W (-spanLen C x) (height p z i)) ↔
    ((a ∈ piece p.top x i ∧ a ∈ piece p.bottom x j) ∧ y ∈ Ico (R p z j) 0 ∧ Bot p z i j C y)
  by_cases ha : a ∈ piece p.bottom x j
  · by_cases hy : y ∈ Ico (R p z j) 0
    · let u := a - R p x j
      change a ∈ Ico (R p x j) (R p x j + x j) at ha
      have hu : u ∈ Ico 0 (x j) := ⟨sub_nonneg.mpr ha.1,sub_lt_iff_lt_add'.mpr ha.2⟩
      have he : a = R p x j+u := by unfold u; ring
      rw [he] at ha ⊢
      constructor
      · rintro ⟨_,hg⟩
        have hit := ho.2 _ _ hu _ hy hg
        exact ⟨⟨hit,ha⟩,hy,(bottom_test Z hd hz hx hI hu hy hit).mp hg⟩
      rintro ⟨⟨hit,_⟩,_,hg⟩
      exact ⟨⟨ha,hy⟩,(bottom_test Z hd hz hx hI hu hy hit).mpr hg⟩
    simp [hy]
  simp [ha]

end Barrier

end Riding

end Defect

end PMix.Fixed
