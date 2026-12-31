module

public import PMix.ProbeConverge

/-! # The displacement limit for all converging (not necessarily fixed) delays -/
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



variable {S : Set (Fin (n+2) × ℝ)} {k : ℕ → ℕ}
open PMix.Motion

theorem hit_displacement (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    (ht : 0 ≤ t) (hk : Tendsto (fun j ↦ (U.scaleAt ω (b j))⁻¹*(k j:ℝ)) atTop (𝓝 t))
    (hm : MeasurableSet S) (hs : ((A.Frame u).area.map (A.Frame u).token) (frontier S) = 0) :
    Tendsto (fun j ↦ moves (exchange (evenOrder n) (U.family.parameter ω))
      (A.chain.hits (b j) S) (k j)) atTop
      (𝓝 ((A.Frame u).area.real ((A.Frame u).fault ((A.Frame u).token ⁻¹' S) t))) := by
  rw [← A.token_mass u t hm]
  have h := area_limit (M := volume) (Z := boxPlane δ) compact_plane.measurableSet
    compact_plane.measure_lt_top.ne (fun j ↦ A.mbreak (S:=S) (b j) (k j))
    ((dispute_meas (A.flow_meas u t) (hm.preimage (A.Frame u).mtokenP)).inter
      (domain_meas u.val.1.1 u.val.1.2))
    (fun j ↦ inter_subset_right.trans (A.bounded_domain (b j)))
    (A.break_limit hbig hb ht hk hs)
  exact h.congr (fun j ↦ A.break_mass _ _)

end Admitted
end PMix.Reversal.Atlas
