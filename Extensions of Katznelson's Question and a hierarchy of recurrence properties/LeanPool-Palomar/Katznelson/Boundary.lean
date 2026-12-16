module
public import Katznelson.Factor
public import Mathlib.Topology.Baire.CompleteMetrizable

/-! The simultaneous small-boundary argument, using Baire on the
radius line and disjointness of concentric spheres. -/
@[expose] public section
noncomputable section
namespace Katznelson.System
open MeasureTheory Set TopologicalSpace Metric
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  {T : System X}

def ThinFrontier (T : System X) (V : Set X) :=
  ∀ μ ∈ T.Boundary, (μ : Measure X) (frontier V) = 0

theorem inside [MetrizableSpace X] (hct : T.Boundary.Countable)
    {U : Set X} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ T.ThinFrontier V := by
  let := metrizableSpaceMetric X
  obtain ⟨x,hx⟩ := hne
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp ho x hx
  let A := {r : ℝ | ∃ μ ∈ T.Boundary, 0 < (μ : Measure X) (sphere x r)}
  have hc : A.Countable := by
    have he : A = ⋃ μ ∈ T.Boundary, {r : ℝ | 0 < (μ : Measure X) (sphere x r)} := by
      ext
      simp [A]
    rw [he]
    apply hct.biUnion
    intro μ _
    apply Measure.countable_meas_pos_of_disjoint_iUnion (fun _ => isClosed_sphere.measurableSet)
    intro a b hab
    exact disjoint_left.mpr fun y hy hy' => hab
      ((mem_sphere.mp hy).symm.trans (mem_sphere.mp hy'))
  have hd := dense_biInter_of_isOpen (S := A)
    (fun _ _ => isOpen_compl_singleton) hc (fun r _ => dense_compl_singleton r)
  obtain ⟨r,⟨hr,hr'⟩,ha⟩ := hd.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hε)
  refine ⟨ball x r,(ball_subset_ball hr'.le).trans hsub,isOpen_ball,⟨x,mem_ball_self hr⟩,?_⟩
  intro μ hμ
  apply measure_mono_null frontier_ball_subset_sphere
  apply nonpos_iff_eq_zero.mp
  exact le_of_not_gt fun h => mem_iInter₂.mp ha r ⟨μ,hμ,h⟩ (mem_singleton r)

end Katznelson.System
end
