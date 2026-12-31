module

public import PMix.SeenBoth

/-! # Recoding a later observation into an earlier chart -/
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



def rescan (U : Atlas n) (ω : ℕ → Fin U.L.m) (j : ℕ) (p : Plane) :=
  resolve U ω j (planeStretch (U.shrinkAt ω j 1) p)

include A in
theorem resize_source (j : ℕ) (p : Plane) :
    source (U.family.parameter ω) (U.scaleAt ω j) (planeStretch (U.shrinkAt ω j 1) p) =
    source (U.family.parameter ω) (U.scaleAt ω (j+1)) p := by
  have h := (A.scale_pos j).ne'
  have k := (A.scale_pos (j+1)).ne'
  obtain ⟨a,b⟩ := p
  unfold source
  congr 1
  ext <;> simp only [planeStretch,Prod.map_apply,shrinkAt] <;> field_simp

include A in
theorem rescan_scan (j : ℕ) (hp : p ∈ squareUnit) :
    rescan U ω j ((U.stage ω (j+1)).scan p) = (U.stage ω j).scan p := by
  have h : source (U.family.parameter ω) (U.scaleAt ω (j+1)) ((U.stage ω (j+1)).scan p) = p :=
    (U.stage ω (j+1)).source_scan (U.family.normalized ω) (A.scale_pos _) hp
  rw [rescan,resolve,A.resize_source,h]

include A in
theorem mrescan (j : ℕ) : Measurable (rescan U ω j) :=
  (A.scan_mp j).measurable.comp ((msource _).comp
    (planeStretch_area (div_pos (A.scale_pos j) (A.scale_pos (j+1))).ne').measurable)

end Admitted
end PMix.Reversal.Atlas
