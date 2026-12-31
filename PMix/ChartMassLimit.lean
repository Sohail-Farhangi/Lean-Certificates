module

public import PMix.ChartBox
public import PMix.ChartDisputeLimit

/-! # Convergence of the displacement probabilities -/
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



theorem mass_limit (i : Fin (n+2)) (ht : 0 ≤ t) (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) :
    Tendsto (fun j ↦ μ.real (Cuts.failAt (exchange (evenOrder n) (U.family.parameter ω))
        (Motion.flag (A.chain.blockSet (b j) i (delay U ω (δ/6) (b j)))) (delay U ω t (b j))))
      atTop (𝓝 ((A.Frame u).area.real ((A.Frame u).fault (A.target u i) t))) := by
  rw [← A.limit_mass]
  have h := area_limit (M := volume) (Z := boxPlane δ) compact_plane.measurableSet
    compact_plane.measure_lt_top.ne (fun j ↦ A.error_meas t i (b j))
    ((dispute_meas (A.flow_meas u t) (slice_meas u.val.1.1 i (δ/6))).inter
      (domain_meas u.val.1.1 u.val.1.2))
    (fun j ↦ inter_subset_right.trans (A.bounded_domain (b j)))
    (A.dispute_limit i ht hbig hb)
  exact h.congr' ((hbig.eventually A.delay_fits).mono fun j hj ↦ A.finite_mass t i hj)

end Admitted
end PMix.Reversal.Atlas
