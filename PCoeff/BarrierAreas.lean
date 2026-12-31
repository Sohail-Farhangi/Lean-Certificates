module

public import PCoeff.BarrierSet
public import PCoeff.BarrierSum

/-! # Factoring the upper portions -/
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


theorem portion_area (Z : Floor W p x z d P) (hd : 0 < d) (hz : 0 ≤ ∑ l, z l)
    (hx : Independent x) (hI : End p i B C) (hs : 0 < spanLen C x)
    (hl : spanLen C x ≤ x i) (j : Fin k) :
    volume.real (portion p x z i (success W P p x z i C) j) =
      share (piece p.bottom x i) (piece p.top x j) * volume.real (upperSet p z i j C) := by
  rw [share,← measureReal_prod_prod,← Measure.volume_eq_prod]
  congr 1
  ext ⟨a,y⟩
  change ((a ∈ piece p.bottom x i ∧ y ∈ Ico 0 (L p z i)) ∧
    (a-p.jump x i,y) ∈ success W P p x z i C) ∧ a ∈ piece p.top x j ↔
    (a ∈ piece p.bottom x i ∧ a ∈ piece p.top x j) ∧ y ∈ upperSet p z i j C
  constructor
  · rintro ⟨⟨⟨ha,hy⟩,hg⟩,hb⟩
    exact ⟨⟨ha,hb⟩,(portion_test Z hd hz hx hI hs hl ha hb hy).mp hg⟩
  rintro ⟨⟨ha,hb⟩,hg⟩
  exact ⟨⟨⟨ha,hg.1⟩,(portion_test Z hd hz hx hI hs hl ha hb hg.1).mpr hg⟩,hb⟩

theorem only_cap (Z : Floor W p x z d P) (ho : Seen P A (piece p.top x i) p x z) :
    ∑ j, volume.real (cap p x z j ∩ (Function.uncurry P ⁻¹' A)) =
      volume.real (cap p x z i ∩ (Function.uncurry P ⁻¹' A)) := by
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
  intro j _ hj
  rw [show cap p x z j ∩ (Function.uncurry P ⁻¹' A) = ∅ from ?_,measureReal_empty]
  apply eq_empty_of_forall_notMem
  rintro ⟨a,y⟩ ⟨⟨ha,hy⟩,hg⟩
  let u := a - L p x j
  change a ∈ Ico (L p x j) (L p x j + x j) at ha
  have hu : u ∈ Ico 0 (x j) := ⟨sub_nonneg.mpr ha.1,sub_lt_iff_lt_add'.mpr ha.2⟩
  have he : a = L p x j+u := by unfold u; ring
  change P a y ∈ A at hg
  rw [he] at hg
  exact hj (piece_unique Z.widths (cell_piece hu) (ho.1 _ _ hu y hy hg)
    (Z.valid.2.2 j).1 (Z.valid.2.2 i).1)

end Barrier

end Riding

end Defect

end PMix.Fixed
