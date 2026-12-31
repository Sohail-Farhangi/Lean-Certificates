module

public import PCoeff.FlowRecovery

/-! # A lower bound for agreement in each rectangle -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


omit [MeasurableEq X] [IsFiniteMeasure μ]

theorem gain (Z : Floor W p x z d P) (hm : Measurable (Function.uncurry P))
    (hs : |s| ≤ d) (hw : ∀ i, d ≤ x i) (f : Fin k → ℝ) (i : Fin k) :
    L p z i * share (Edge.good p x f s) (piece p.top x i) +
      dn p z i * share (Edge.good p x f s) (piece p.bottom x i) ≤
        volume.real ((cell Z hm i).pull (seek W s (height p z ⬝ᵥ f))) := by
  let G := Edge.good p x f s
  let E := zone G (L p x i) (x i) 0 (L p z i)
  let F := zone G (R p x i) (x i) (L p z i) (roof p z i)
  have hd : Disjoint E F := by
    apply Set.disjoint_left.mpr
    exact fun _ he hf ↦ (he.2.2).not_ge hf.2.1
  have hf : MeasurableSet F :=
    (((meas_good ..).inter measurableSet_Ico).preimage
      (measurable_id.add_const _)).prod measurableSet_Ico
  have hr : L p z i ≤ roof p z i := by rw [roof]; linarith only [Z.below i]
  have he := recover Z hm hs hw f i
  refine le_trans (b := volume.real (E ∪ F)) ?_ (measureReal_mono he
    (measure_ne_top_of_subset inter_subset_left ?_))
  · rw [measureReal_union hd hf (zone_finite _ _ _ _ _) (zone_finite _ _ _ _ _)]
    unfold E F
    rw [zone_vol _ _ _ (Z.above i),zone_vol _ _ _ hr,sub_zero,
      show roof p z i - L p z i = dn p z i by rw [roof,dn]; unfold R;ring]
    exact le_rfl
  rw [Box.pane,Measure.volume_eq_prod,Measure.prod_prod]
  exact ENNReal.mul_ne_top (by simp) (by simp)

end Defect
end PMix.Fixed
