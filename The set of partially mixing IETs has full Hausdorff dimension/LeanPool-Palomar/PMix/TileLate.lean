module

public import PMix.TileCaptureLate
public import PMix.TileClose

/-! # A measurable transfer function becomes constant in measure on every late tower -/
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


variable {g : (P.rows A 0).Points → ℂ}

theorem tile_late (hz : P.Tracks z) (hg : IsPhase g)
    (hi : Hull.Fixed (P.rows A 0).area (action (P.rows A 0).V) ((P.rows A 0).voice (z 0)) g)
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    ∀ᶠ j in atTop, ∀ i : Fin (n+2), ∃ c : ℂ, ‖c‖ = 1 ∧ (P.rows A j).area.real
      ((P.rows A j).tile i ∩ {p | 3*r ≤ ‖P.recoded A z g j p-c‖}) < b := by
  obtain ⟨d,hd,h⟩ := weighted_phase hr hb
  filter_upwards [P.capture_late A (hz.1 0) hg hr (show 0 < d*b/2 by positivity)] with j hj
  intro i
  let R := P.rows A j
  have : IsProbabilityMeasure R.area := A.probability _
  have M := P.from_start A j
  have hu := M.recode_unit (P.rows A 0) R (hz.1 0) hg
  exact R.tile_close (hz.1 j) hu (M.recode_fixed _ _ (hz.2 j) (hz.1 0) hi) hd hb hj i
    (fun hl ↦ h _ _ hl _ hu.2)

end Path
end PMix.Reversal.Atlas
