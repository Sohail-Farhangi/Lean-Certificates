module

public import PCoeff.BeamEnergy
public import PCoeff.SmoothStep

/-! # The smooth density from a joint sample of widths and times -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
variable {P : Law ι} {Q : Law κ} {y : ι → Space d} {t : κ → ℝ} {r s R A J τ : ℝ}


variable {u : ι → ℝ}

def blur (P : Law ι) (y : ι → Space d) (u : ι → ℝ) (r : ℝ) (x z : Space d) :=
  P.avg (fun i ↦ smooth r (x+u i • z+y i))

theorem blur_cont (hr : 0 < r) (P : Law ι) (y : ι → Space d) (u : ι → ℝ) (x : Space d) :
    Continuous (blur P y u r x) := by
  apply P.avg_cont (f := fun i z ↦ smooth r (x+u i • z+y i))
  intro i
  exact (smooth_cont hr d).comp (by fun_prop)

theorem blur_shift (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r)
    (P : Law ι) (y : ι → Space d) (u : ι → ℝ) (x z : Space d) :
    blur P y u s x z - blur P y u r x z =
      ∫ v, outer r s v * beam P y u r s (x+v) z := by
  have hi := fun i ↦ outer_weighted hr hs hsr
    (f := fun v ↦ detail r s (x+v+u i • z+y i)) (by unfold detail bump cone; fun_prop)
  simp only [blur,← P.sub,beam,← P.left]
  rw [P.avg_integral hi]
  apply congrArg P.avg
  funext i
  rw [smooth_diff hr hs]
  apply integral_congr_ae
  filter_upwards with v
  rw [show x + u i • z + y i + v = x + v + u i • z + y i by abel]

theorem beam_sq_int (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r)
    (P : Law ι) (y : ι → Space d) (u : ι → ℝ) (z : Space d) :
    Integrable (fun x ↦ (beam P y u r s x z)^2) volume := by
  simp only [beam,P.square]
  exact P.avg_int fun i ↦ P.avg_int fun j ↦ cross_int hr hs hsr (u i) (u j) (y i) (y j) z

end Radial

end PMix.Fixed
