module

public import PMix.TileGateMass
public import PMix.TilePersist
public import PMix.TileGateClose
public import PMix.TileEdgeForces
public import PMix.TileFreeState
public import PMix.TileLate

/-! # Limit formulas on transitions of the compact family of charts -/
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

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}


open PMix.Twist Figure
variable {i k : Fin (n+2)} {v : ℕ → U.states ω}


theorem gate_positive (hu : Tendsto (fun j ↦ (v j).val) atTop (𝓝 u.val))
    (he : Edge u.val.1.1 i k) :
    ∃ d > 0, ∀ᶠ j in atTop, d ≤ (A.Frame (v j)).area.real ((A.Frame (v j)).gate δ i k) := by
  obtain ⟨a,b,hab,h⟩ := he.persists (u:=fun j ↦ (v j).val.1.1) hu.fst_nhds.fst_nhds
  have hd := A.reg.rich.pos
  refine ⟨(b-a)*δ,mul_pos (sub_pos.mpr hab) hd,?_⟩
  filter_upwards [h] with j hj
  have : IsProbabilityMeasure (A.Frame (v j)).area := A.probability _
  exact (A.Frame (v j)).gate_mass hab hj.1 hj.2.1 hj.2.2.1 hj.2.2.2 hd
    (A.lower_roof _ _) (A.lower_roof _ _)

def GateTest (u : U.states ω) (c z : Fin (n+2) → ℂ) (r : ℝ) :=
  ∀ i k, 2*r ≤ (A.Frame u).area.real ((A.Frame u).gate δ i k) →
    ‖c i - z i*c k‖ < 6*r

theorem gate_limit {r : ℕ → ℝ} {c z : Fin (n+2) → ℂ} {f g : ℕ → Fin (n+2) → ℂ}
    (hu : Tendsto (fun j ↦ (v j).val) atTop (𝓝 u.val))
    (hc : Tendsto f atTop (𝓝 c)) (hz : Tendsto g atTop (𝓝 z)) (hr : Tendsto r atTop (𝓝 0))
    (hg : ∀ j, A.GateTest (v j) (f j) (g j) (r j)) (he : Edge u.val.1.1 i k) :
    c i = z i * c k := by
  obtain ⟨d,hd,h⟩ := A.gate_positive hu he
  have hl := ((tendsto_pi_nhds.mp hc i).sub
    ((tendsto_pi_nhds.mp hz i).mul (tendsto_pi_nhds.mp hc k))).norm
  have ht : Tendsto (fun j ↦ 2*r j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hr.const_mul 2
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  rw [← mul_zero (6:ℝ)]
  refine le_of_tendsto_of_tendsto hl (hr.const_mul 6) ?_
  filter_upwards [h,ht.eventually (gt_mem_nhds hd)] with j hj hk
  exact (hg j i k ((le_of_lt hk).trans hj)).le

end Admitted
end PMix.Reversal.Atlas
