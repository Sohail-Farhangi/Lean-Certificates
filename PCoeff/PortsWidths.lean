module

public import PCoeff.PortsAlpha

/-! # Width accounting at and beyond the dominant pair -/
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


theorem alpha_le (hx : ∀ l, 0 < x l) (i j : Fin k) :
    alpha p x i j ≤ x j := by
  have he := share_compl (G:=piece p.bottom x i) measurableSet_Ico p.top hx j
  exact (le_add_of_nonneg_right measureReal_nonneg).trans_eq he

theorem alpha_home (hI : End p i B C) (hx : ∀ l, 0 < x l) (hd : spanLen C x ≤ x i) :
    alpha p x i i + spanLen C x = x i := by
  have he := share_compl (G:=Hinge.cell p i x) measurableSet_Ico p.bottom hx i
  rw [loss_jump (hI.jump x) (spanLen_nonneg C hx) hd,share,Set.inter_comm] at he
  exact he

theorem alpha_fringe (hI : End p i B C) (hx : ∀ l, 0 < x l) (hd : spanLen C x ≤ x i) :
    ∑ j ∈ Finset.univ.erase i, alpha p x i j = spanLen C x := by
  have he := alpha_total hI.valid hx i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at he
  exact add_left_cancel (he.trans (alpha_home hI hx hd).symm)

end Ports

end Riding

end Defect

end PMix.Fixed
