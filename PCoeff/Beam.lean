module

public import PCoeff.Cloud
public import Mathlib.Tactic.Abel

/-! # Euclidean energy of an average of line differences -/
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


def beam (P : Law ι) (y : ι → Space d) (t : ι → ℝ) (r s : ℝ) (x z : Space d) :=
  P.avg (fun i ↦ detail r s (x + t i • z + y i))

theorem beam_cont (P : Law ι) (y : ι → Space d) (u : ι → ℝ) (r s : ℝ) :
    Continuous (Function.uncurry (beam P y u r s)) := by
  unfold Function.uncurry beam Law.avg detail bump cone
  fun_prop

theorem translated (r s a b : ℝ) (p q z : Space d) :
    (∫ x, detail r s (x+a • z+p)*detail r s (x+b • z+q)) =
    ∫ x, detail r s x * detail r s (x+(q-p)+(b-a) • z) := by
  conv_rhs => rw [← integral_add_right_eq_self _ (a • z + p)]
  apply integral_congr_ae
  filter_upwards with x
  rw [sub_smul,← add_assoc x (a • z) p]
  congr 2
  abel

theorem cross_int (hr : 0 < r) (hs : 0 < s) (hsr : s ≤ r)
    (a b : ℝ) (p q z : Space d) :
    Integrable (fun x ↦ detail r s (x+a • z+p)*detail r s (x+b • z+q)) volume := by
  refine shift_int ?_ (a • z+p) r ?_
  · unfold detail bump cone
    fun_prop
  intro x h
  rw [add_assoc,detail_zero hr hs hsr h.le,zero_mul]

end Radial

end PMix.Fixed
