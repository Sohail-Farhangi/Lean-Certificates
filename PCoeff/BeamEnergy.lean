module

public import PCoeff.Beam
public import PCoeff.OffAverage

/-! # Expanding the energy as a pair average -/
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


variable (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r)
include hr hs hsr

theorem paired_outer (R a : ℝ) (p : Space d) :
    Integrable (fun z ↦ cone R z * ∫ x, detail r s x * detail r s (x+p+a • z)) volume := by
  have h := (paired_int hr hs hsr R a p).integral_prod_left
  refine h.congr ?_
  filter_upwards with z
  dsimp only [Function.uncurry]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  ring

theorem beam_square (P : Law ι) (y : ι → Space d) (u : ι → ℝ) (z : Space d) :
    (∫ x, (beam P y u r s x z)^2) =
    P.avg (fun i ↦ P.avg fun j ↦
      ∫ x, detail r s x * detail r s (x+(y j-y i)+(u j-u i) • z)) := by
  simp only [beam,P.square]
  have hi := fun i j ↦ cross_int hr hs hsr (u i) (u j) (y i) (y j) z
  rw [P.avg_integral (fun i ↦ P.avg_int (hi i))]
  apply congrArg P.avg
  funext i
  rw [P.avg_integral (hi i)]
  simp only [translated]

theorem beam_energy (P : Law ι) (y : ι → Space d) (u : ι → ℝ) (R : ℝ) :
    (∫ z, cone R z * ∫ x, (beam P y u r s x z)^2) =
    P.avg (fun i ↦ P.avg fun j ↦ paired r s R (u j-u i) (y j-y i)) := by
  simp only [beam_square hr hs hsr,← P.left]
  have hi := fun i j ↦ paired_outer hr hs hsr R (u j-u i) (y j-y i)
  rw [P.avg_integral (fun i ↦ P.avg_int (hi i))]
  apply congrArg P.avg
  funext i
  exact P.avg_integral (hi i)

end Radial

end PMix.Fixed
