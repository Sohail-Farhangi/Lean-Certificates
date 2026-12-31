module

public import PCoeff.PortsTop

/-! # The overlaps of a fixed bottom interval with the top row -/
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


def alpha (p : Rows (Fin k)) (x : Fin k → ℝ) (i j : Fin k) :=
  share (piece p.bottom x i) (piece p.top x j)

theorem alpha_total (hp : p.Valid) (hx : ∀ l, 0 < x l) (i : Fin k) :
    ∑ j, alpha p x i j = x i := by
  have he : (⋃ j, piece p.bottom x i ∩ piece p.top x j) = piece p.bottom x i := by
    refine Subset.antisymm (iUnion_subset fun j ↦ inter_subset_left) ?_
    intro a ha
    obtain ⟨j,hj⟩ := hp.top_cover
      (piece_subset_base hp.2.1 (fun l ↦ (hp.2.2 l).2) hx i ha)
    exact mem_iUnion.mpr ⟨j,ha,hj⟩
  have hd : Pairwise (Function.onFun Disjoint
      (fun j ↦ piece p.bottom x i ∩ piece p.top x j)) := by
    intro l j hlj
    exact Set.disjoint_left.mpr fun _ hl hj ↦
      hlj (piece_unique hx hl.2 hj.2 (hp.2.2 l).1 (hp.2.2 j).1)
  unfold alpha share
  rw [← measureReal_iUnion_fintype hd (fun _ ↦ measurableSet_Ico.inter measurableSet_Ico)
    (fun _ ↦ measure_ne_top_of_subset inter_subset_left (by simp [piece])),he,piece,
    Real.volume_real_Ico,add_sub_cancel_left,max_eq_left (hx i).le]

end Ports

end Riding

end Defect

end PMix.Fixed
