module

public import PCoeff.StrandCont

/-! # The oriented candidate condition is Borel -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}


theorem cheap_meas (p : Rows (Fin k)) (w : Fin k) (u : ℝ) :
    MeasurableSet {a : (Fin k → ℝ) × (Fin k → ℝ) | Cheap p w a.1 a.2 u} := by
  by_cases h : ∃ A, p.top = A ++ [w]
  · simp only [Cheap,h,true_and,ofPred_and]
    have hj : Continuous (fun x ↦ p.jump x w) :=
      (Score.pos_cont p.bottom w).sub (Score.pos_cont p.top w)
    refine (measurableSet_le measurable_const (Finset.measurable_fun_sum _
      (fun i _ ↦ (measurable_pi_apply i).comp measurable_snd))).inter
        ((measurableSet_lt (measurable_const.mul (hj.abs.measurable.comp measurable_fst))
          ((measurable_pi_apply w).comp measurable_fst)).inter ?_)
    exact measurableSet_le (Finset.measurable_fun_sum _ (fun i _ ↦ (burden_cont p w i).measurable))
      (measurable_const.mul (Sector.pairing_cont (H:=row p)).measurable)
  simp [Cheap,h]

end Strand

end Hinge

end Prism
end PMix.Fixed
