module

public import PCoeff.ArcRead

/-! # Equality of the suspension score and the starting endpoint score -/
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





omit [IsFiniteMeasure μ] in
theorem exact_value (h : Room m x z d g) (hc : Calibrated Z hm (height p z ⬝ᵥ x))
    (hs : |s| ≤ d) (he : Edge.Separated p (height p z)) (ht : 0 < t)
    (hw : cost (height p z) w = t) :
    Edge.value p x z (vector w) s = (height p z ⬝ᵥ x) * μ.real (seek W s t) := by
  rw [hc _ (seek_meas W s _),Edge.value,Edge.weight,tally,tally,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let f := vector w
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
  rw [exact_zone h Z hm hs he ht hw i]
  change _ = volume.real (E ∪ F)
  rw [measureReal_union hd hf (zone_finite _ _ _ _ _) (zone_finite _ _ _ _ _)]
  unfold E F
  rw [zone_vol _ _ _ (Z.above i),zone_vol _ _ _ hr,sub_zero,
    show roof p z i - L p z i = dn p z i by rw [roof,dn]; unfold R;ring]
  rfl

end Defect

end PMix.Fixed
