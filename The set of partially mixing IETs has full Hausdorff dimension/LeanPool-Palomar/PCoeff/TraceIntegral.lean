module

public import PCoeff.TraceAverage
public import PCoeff.Blur
public import PCoeff.RayEnergy

/-! # Passing the displacement integral to a reverse-column law -/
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


variable {γ : Type*} [Fintype γ] {T : Law γ} {v : γ → Space d} {B : ℝ}
variable {u : ι → ℝ}

set_option maxHeartbeats 900000 in
theorem center_bound (hr : 0 < r) (h : T.Bound v r B)
    (P : Law ι) (y : ι → Space d) (u : ι → ℝ) (z : Space d) :
    T.avg (fun i ↦ (blur P y u (r/256) (v i) z-blur P y u r (v i) z)^2) ≤
      traceConst d * B * ∫ x, (beam P y u r (r/256) x z)^2 := by
  have hs : 0 < r/256 := by positivity
  have hsr : r/256 ≤ r := by linarith
  have hc : Continuous (fun x ↦ beam P y u r (r/256) x z) :=
    by unfold beam Law.avg detail bump cone; fun_prop
  simp only [blur_shift hr hs hsr]
  exact trace_avg hr h hc (beam_sq_int hr hs hsr P y u z)

theorem beam_outer_int (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r)
    (P : Law ι) (y : ι → Space d) (u : ι → ℝ) (R : ℝ) :
    Integrable (fun z ↦ cone R z * ∫ x, (beam P y u r s x z)^2) volume := by
  simp only [beam_square hr hs hsr,← P.left]
  exact P.avg_int fun i ↦ P.avg_int fun j ↦ paired_outer hr hs hsr R (u j-u i) (y j-y i)

theorem cone_weight {f : Space d → ℝ} (R : ℝ) (hf : Continuous f) :
    Integrable (fun z ↦ cone R z*f z) volume :=
  loc_int ((cone_cont _).mul hf) R fun _ hz ↦ mul_eq_zero_of_left (cone_zero hz.le) _

theorem trace_integral (hr : 0 < r) (h : T.Bound v r B)
    (P : Law ι) (y : ι → Space d) (u : ι → ℝ) (R : ℝ) :
    (∫ z, cone R z*T.avg (fun i ↦
      (blur P y u (r/256) (v i) z-blur P y u r (v i) z)^2)) ≤
    traceConst d * B * ∫ z, cone R z * ∫ x, (beam P y u r (r/256) x z)^2 := by
  have hs : 0 < r/256 := by positivity
  have hsr : r/256 ≤ r := by linarith
  have hi : ∀ i, Continuous (fun z ↦ (blur P y u (r/256) (v i) z-blur P y u r (v i) z)^2) := fun i ↦ ((blur_cont hs P y u (v i)).sub (blur_cont hr P y u (v i))).pow 2
  rw [← integral_const_mul]
  refine integral_mono (cone_weight R (T.avg_cont hi))
    ((beam_outer_int hr hs hsr P y u R).const_mul _) (fun z ↦ ?_)
  dsimp only
  rw [mul_left_comm (traceConst d * B)]
  exact mul_le_mul_of_nonneg_left (center_bound hr h P y u z) (cone_nn _ _)

end Radial

end PMix.Fixed
