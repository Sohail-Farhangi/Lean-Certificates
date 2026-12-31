module

public import PMix.SeenTransport
public import PMix.SeenOld

/-! # Exact recoding of pictures, retaining the original coordinates -/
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



variable {k : ℕ → ℕ} {v : U.states ω} {J L : ProbabilityMeasure Picture}

include A in
theorem reframe_record (j k : ℕ) :
    MeasurePreserving (Prod.map (reframe U ω j) (id : Plane → Plane))
      (recordLaw U ω (j+1) k) (recordLaw U ω j k) := by
  have ho := A.record_mp (j+1) k
  have hm : Measurable (Prod.map (reframe U ω j) (id : Plane → Plane)) :=
    (A.reframe_preserves j k).measurable.prodMap measurable_id
  have he : Prod.map (reframe U ω j) (id : Plane → Plane) ∘ recordAt U ω (j+1) k =ᵐ[μ.prod μ]
      recordAt U ω j k := by
    filter_upwards [square_full,(toss_mp (U.family.normalized ω) k).quasiMeasurePreserving.ae
      square_full] with p hp hk
    exact Prod.ext (Prod.ext (A.rescan_scan j hp) (A.rescan_scan j hk)) rfl
  refine ⟨hm,?_⟩
  rw [← ho.map_eq,Measure.map_map hm ho.measurable,Measure.map_congr he]
  exact (A.record_mp j k).map_eq

end Admitted
end PMix.Reversal.Atlas
