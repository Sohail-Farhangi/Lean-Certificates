module

public import PCoeff.BarrierPortion

/-! # Partitioning the upper strip by its landing label -/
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


theorem arrival_sum (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hI : MeasurableSet I) (z : Fin k → ℝ) (i : Fin k) :
    volume.real (cap p x z i ∩ I) = ∑ j, volume.real (portion p x z i I j) := by
  have he : arrivalBox p x z i I = ⋃ j, portion p x z i I j := by
    refine Subset.antisymm ?_ (iUnion_subset fun j ↦ inter_subset_left)
    intro q hq
    have ha := piece_subset_base hp.2.1 (fun l ↦ (hp.2.2 l).2) hx i hq.1.1
    obtain ⟨j,hj⟩ := hp.top_cover ha
    exact mem_iUnion.mpr ⟨j,hq,hj⟩
  rw [arrival_area,he]
  have hfin (j) : volume (portion p x z i I j) ≠ ⊤ := by
    apply measure_ne_top_of_subset _ (Stamp.Pane.finite (R p x i) 0 (x i) (L p z i))
    rw [block,zero_add]
    exact fun q hq ↦ hq.1.1
  apply measureReal_iUnion_fintype _ (portion_meas hI i) hfin
  intro l j hlj
  exact Set.disjoint_left.mpr fun q hl hj ↦
    hlj (piece_unique hx (t:=q.1) hl.2 hj.2 (hp.2.2 l).1 (hp.2.2 j).1)

end Barrier

end Riding

end Defect

end PMix.Fixed
