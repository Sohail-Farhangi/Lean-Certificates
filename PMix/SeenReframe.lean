module

public import PMix.SeenResize

/-! # Exact compatibility between observations at adjacent scales -/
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



def reframe (U : Atlas n) (ω : ℕ → Fin U.L.m) (j : ℕ) :=
  Prod.map (rescan U ω j) (rescan U ω j)

include A in
theorem reframe_preserves (j k : ℕ) :
    MeasurePreserving (reframe U ω j) (seen U ω (j+1) k) (seen U ω j k) := by
  have ho := A.obs_mp (j+1) k
  have hm : Measurable (reframe U ω j) := (A.mrescan j).prodMap (A.mrescan j)
  have he : reframe U ω j ∘ observe U ω (j+1) k =ᵐ[μ.prod μ] observe U ω j k := by
    filter_upwards [square_full,(toss_mp (U.family.normalized ω) k).quasiMeasurePreserving.ae
      square_full] with p hp hk
    exact Prod.ext (A.rescan_scan j hp) (A.rescan_scan j hk)
  refine ⟨hm,?_⟩
  rw [← ho.map_eq,Measure.map_map hm ho.measurable,Measure.map_congr he]
  exact (A.obs_mp j k).map_eq

end Admitted
end PMix.Reversal.Atlas
