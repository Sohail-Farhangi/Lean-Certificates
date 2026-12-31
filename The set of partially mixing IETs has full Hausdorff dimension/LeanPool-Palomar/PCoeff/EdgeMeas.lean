module

public import PCoeff.EdgeGood

/-! # Measurability of the endpoint event with no independence assumption -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}

variable {u w : List (Fin k)} {v : Fin k → ℝ}


theorem meas_path (p : Rows (Fin k)) (x : Fin k → ℝ) (w : List (Fin k))
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {t | follows p x w (f t) (g t)} := by
  induction w generalizing f with
  | nil => exact measurableSet_eq_fun hf hg
  | cons i w ih =>
    exact (measurableSet_Ico.preimage hf).inter (ih ((Order.measurable_iet p x).comp hf))

theorem meas_good (p : Rows (Fin k)) (x v : Fin k → ℝ) (s : ℝ) :
    MeasurableSet (good p x v s) := by
  have hf : Measurable (first s) := measurable_id.sub_const _
  have hg : Measurable (last s) := measurable_id.sub_const _
  let E := {w : List (Fin k) | w ≠ [] ∧ height p (vector w - v) = 0}
  have he : {t | Match p x v (first s t) (last s t)} =
      ⋃ w ∈ E, {t | follows p x w (first s t) (last s t)} := by
    ext t
    simp only [Match,E,Set.mem_ofPred_eq,Set.mem_iUnion]
    aesop
  have hm : MeasurableSet {t | Match p x v (first s t) (last s t)} := by
    rw [he]
    exact MeasurableSet.biUnion (Set.to_countable E) fun w _ ↦ meas_path p x w hf hg
  exact (measurableSet_Ico.preimage hf).inter ((measurableSet_Ico.preimage hg).inter hm)

end Edge

end PMix.Fixed
