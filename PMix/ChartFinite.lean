module

public import PMix.ChartSquare

/-! # The exact change-of-coordinates formula at integer heights -/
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
theorem translate_meas (t : ℝ) (j : ℕ) : Measurable (translate U ω t j) :=
  ((U.stage ω j).scan_area (U.family.normalized ω) (A.scale_pos j)).measurable.comp
    ((toss_mp (U.family.normalized ω) (delay U ω t j)).measurable.comp (msource _))

def testAt (U : Atlas n) (ω : ℕ → Fin U.L.m) (δ : ℝ) (i : Fin (n+2)) (j : ℕ) :=
  sliceAt (U.wAt ω j) i ((U.scaleAt ω j)⁻¹ * delay U ω (δ/6) j)

def errorAt (U : Atlas n) (ω : ℕ → Fin U.L.m) (δ t : ℝ) (i : Fin (n+2)) (j : ℕ) :=
  dispute (translate U ω t j) (testAt U ω δ i j) ∩ domain (U.wAt ω j) (U.rAt ω j)

theorem finite_mass (t : ℝ) (i : Fin (n+2)) {j : ℕ}
    (hj : A.chain.Fits j (delay U ω (δ/6) j)) :
    volume.real (errorAt U ω δ t i j) =
    μ.real (Cuts.failAt (exchange (evenOrder n) (U.family.parameter ω))
      (Motion.flag (A.chain.blockSet j i (delay U ω (δ/6) j))) (delay U ω t j)) := by
  rw [← toss_dispute]
  apply scan_loss ((U.stage ω j).scan_area (U.family.normalized ω) (A.scale_pos j))
    (A.translate_meas t j) (slice_meas _ _ _) (toss_mp (U.family.normalized ω) _)
  · filter_upwards [square_full] with p hp
    exact (U.stage ω j).scan_slice (i := i) (U.family.normalized ω) (A.scale_pos j) hp
      (A.chain.fits_small hj i)
  filter_upwards [square_full] with p hp
  unfold translate scaleAt roofAt
  rw [(U.stage ω j).source_scan (U.family.normalized ω) (A.scale_pos j) hp]

end Admitted
end PMix.Reversal.Atlas
