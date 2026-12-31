module

public import PCoeff.FabricSnapshots
public import PCoeff.FabricMake
public import PMix.BundlePair

/-! # Measurable suspensions with prescribed combinatorics -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.RoofMap PMix.Reversal.Figure
open scoped Matrix
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}


structure Canopy (Ω : Type*) [MeasurableSpace Ω] (n : ℕ) where
  row : Rows (Fin n)
  m : Order.Marks row
  w : Ω → Fin n → ℝ
  z : Ω → Fin n → ℝ
  d : Ω → ℝ
  g : Ω → ℝ
  room : ∀ u, Defect.Room m (w u) (z u) (d u) (g u)
  mw : Measurable w
  mz : Measurable z

namespace Canopy
variable (M : Canopy Ω n)

def rows (u : Ω) := make (M.room u)
abbrev r (u : Ω) := (M.rows u).r

theorem widths (i : Fin n) : Measurable (fun u ↦ M.w u i) :=
  (measurable_pi_apply i).comp M.mw

theorem ends (l : List (Fin n)) (i : Fin n) :
    Measurable (fun u ↦ position l (M.w u) i) :=
  (PMix.Reversal.Figure.position_cont l i).measurable.comp M.mw

theorem highs (i : Fin n) : Measurable fun u ↦ (M.rows u).high i :=
  (PMix.Reversal.Figure.position_cont M.row.top i).measurable.comp M.mz

theorem heights (i : Fin n) : Measurable fun u ↦ M.r u i :=
  (M.highs i).sub ((PMix.Reversal.Figure.position_cont M.row.bottom i).measurable.comp M.mz)

end Canopy

end Fabric

end PMix.Fixed
