module

public import PMix.ChartMinimum

/-! # From finite itineraries to convergence of rescaled scans -/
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



def resolve (U : Atlas n) (ω : ℕ → Fin U.L.m) (j : ℕ) (p : Plane) :=
  (U.stage ω j).scan (source (U.family.parameter ω) (U.scaleAt ω j) p)

theorem scan_limit {z : ℕ → Plane}
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) (hz : Tendsto z atTop (𝓝 p))
    (hp : p.1 ∈ base u.val.1.1) (hy : 0 ≤ p.2)
    (hu : p.1 ∉ (A.layout u).field) (hv : p.2 ∉ (A.layout u).field) :
    let q := (A.Frame u).read ((A.Frame u).put p.1 p.2)
    q.1 ∉ (A.layout u).field ∧ q.2 - p.2 ∈ (A.layout u).field ∧
      Tendsto (fun j ↦ resolve U ω (b j) (z j)) atTop (𝓝 q) := by
  obtain ⟨l,q,hq⟩ := trail_exists (A.layout u).pos (A.min_roof u) A.reg.rich.pos hp hy
  have hw : Tendsto (U.wAt ω ∘ b) atTop (𝓝 (A.layout u).board.w) := hb.fst_nhds.fst_nhds
  have hr : Tendsto (U.rAt ω ∘ b) atTop (𝓝 (A.layout u).board.r) := hb.fst_nhds.snd_nhds
  have hev := Trail.stable (A.Frame u) hq hw hr hz hu hv
  obtain ⟨kx,ky,Q,fq,h⟩ := hev
  dsimp only
  rw [Trail.read (A.Frame u) hq]
  refine ⟨kx,ky,fq.congr' ?_⟩
  filter_upwards [h] with j hj
  exact ((U.stage ω (b j)).scan_trail (U.family.normalized ω) (A.scale_pos _) hj).symm

end Admitted
end PMix.Reversal.Atlas
