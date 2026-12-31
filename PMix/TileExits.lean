module

public import PMix.TileGateUniform

/-! # Necessary phase convergence for any measurable transfer function -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation


open PMix.Twist PMix.Sectors
variable {z : ℕ → Book (n+2)}


theorem coboundary_exits (hz : P.Tracks z)
    (hc : Coboundary (P.rows A 0).area (P.rows A 0).V ((P.rows A 0).voice (z 0)))
    (i : Fin (n+2)) :
    Tendsto (fun j ↦ z j (Pi.single i 1)) atTop (𝓝 1) := by
  obtain ⟨g,hg,hi⟩ := hc
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨r,hr,h⟩ := A.gate_uniform i he
  filter_upwards [P.tile_late A hz hg hi hr hr] with j hj
  choose c hu hh using hj
  refine h (P.pt j) c (fun l ↦ z j (Pi.single l 1)) hu (fun l ↦ (hz.1 j).unit _) ?_
  intro l k hk
  let R := P.rows A j
  have : IsProbabilityMeasure R.area := A.probability _
  have M := P.from_start A j
  exact R.gate_close (hz.1 j) (M.recode_unit _ _ (hz.1 0) hg)
    (M.recode_fixed _ _ (hz.2 j) (hz.1 0) hi) hh hk

end Path
end PMix.Reversal.Atlas
