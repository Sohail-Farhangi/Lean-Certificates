module

public import PMix.ChartRegion
public import PMix.ChartTarget
public import PMix.Alignment

/-! # Measure of a finite-stage return event -/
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



include A in
theorem region_volume (j k : ℕ) (ε : ℝ) :
    volume (returnRegion U ω j k ε) =
    μ (nearSet (exchange (evenOrder n) (U.family.parameter ω)) k ε) := by
  have hp := (U.stage ω j).scan_area (U.family.normalized ω) (A.scale_pos _)
  have hs : MeasurePreserving (source (U.family.parameter ω) (U.scaleAt ω j))
      (volume.restrict (domain (U.wAt ω j) (U.rAt ω j))) (μ.prod μ) := by
    refine ⟨msource _,?_⟩
    have hh : (μ.prod μ).map (U.stage ω j).scan =
        volume.restrict (domain (U.wAt ω j) (U.rAt ω j)) := hp.map_eq
    rw [← hh,Measure.map_map (msource _) hp.measurable]
    refine Eq.trans ?_ (Measure.map_id (μ := μ.prod μ))
    exact Measure.map_congr (square_full.mono fun _ h ↦
      (U.stage ω j).source_scan (U.family.normalized ω) (A.scale_pos _) h)
  have he := (show MeasurePreserving Prod.fst (μ.prod μ) μ from measurePreserving_fst).comp hs
  have ht := nearSet_measurable (exchange_preserves (evenOrder n)
    (U.family.normalized ω)).measurable k ε
  rw [returnRegion,inter_comm,← Measure.restrict_apply (ht.preimage he.measurable)]
  exact he.measure_preimage ht.nullMeasurableSet

end Admitted
end PMix.Reversal.Atlas
