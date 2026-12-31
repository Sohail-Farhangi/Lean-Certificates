module

public import PMix.TileVisible
public import PMix.TileCombine
public import PMix.PhasePath
public import PMix.TileRecode

/-! # The recoded function is determined to arbitrary accuracy by a horizontal layer -/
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

def recoded (z : ℕ → Book (n+2)) (g : (P.rows A 0).Points → ℂ) (j : ℕ) :=
  Return.recodePhase (P.rows A 0) (P.rows A j) (P.scale j) (z 0) g

theorem capture_late (hz : Tuned (z 0)) (hg : IsPhase g) {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∀ᶠ j in atTop, (P.rows A j).Captured r η (P.recoded A z g j) := by
  obtain ⟨s,hs⟩ := phase_net hr
  let E (i : ↥s) := {p | ‖g p-i.val.val‖ < r}
  have hm i : MeasurableSet (E i) :=
    measurableSet_lt (hg.1.sub measurable_const).norm measurable_const
  filter_upwards [P.visible_late A E hm hη] with j hj
  obtain ⟨F,hf,Z,hZ,hp⟩ := hj
  let C := P.rows A 0
  let R := P.rows A j
  let π := Return.unwrap C R (P.scale j)
  have M := P.from_start A j
  exact R.capture_from (u:=g ∘ π) (fun p ↦ hg.2 _) (M.prephase_valid C R hz)
    (fun _ _ hl ht ↦ M.prephase_flat C R hl ht) hs hf hZ hp

end Path
end PMix.Reversal.Atlas
