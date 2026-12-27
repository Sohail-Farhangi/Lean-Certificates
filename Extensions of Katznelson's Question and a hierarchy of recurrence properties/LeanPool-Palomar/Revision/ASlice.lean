module
public import Revision.AFiber

/-! Measurable L² sections, set to zero on the exceptional fibers. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
variable {Z K : Type} [MeasurableSpace Z] [MeasurableSpace K] {μ : Measure Z}
    (ν : Measure K) [SFinite ν]

open Classical in
def slice (u : Z × K → ℝ) (z : Z) : Lp ℝ 2 ν :=
  if h : MemLp (fun k => u (z,k)) 2 ν then h.toLp _ else 0

omit [MeasurableSpace Z] [SFinite ν] in
theorem slice_eq {u : Z × K → ℝ} {z : Z} (h : MemLp (fun k => u (z,k)) 2 ν) :
    slice ν u z =ᵐ[ν] (fun k => u (z,k)) := by
  rw [slice,dite_eq_left h]
  exact h.coeFn_toLp

theorem good_set {u : Z × K → ℝ} (hu : Measurable u) :
    MeasurableSet {z | MemLp (fun k => u (z,k)) 2 ν} := by
  have ha (z : Z) : Measurable (fun k => u (z,k)) :=
    hu.comp (measurable_const.prodMk measurable_id)
  have he : {z | MemLp (fun k => u (z,k)) 2 ν} =
      {z | Integrable (fun k => u (z,k)^2) ν} :=
    Set.ext fun z => memLp_two_iff_integrable_sq (ha z).aestronglyMeasurable
  rw [he]
  exact measurableSet_integrable (f:=fun z k => u (z,k)^2)
    (show StronglyMeasurable (fun p => u p ^ 2) by fun_prop)

scoped instance lpMeas (ν : Measure K) : MeasurableSpace (Lp ℝ 2 ν) := borel _
scoped instance lpBorel (ν : Measure K) : BorelSpace (Lp ℝ 2 ν) := ⟨rfl⟩

theorem meas_slice [SecondCountableTopology (Lp ℝ 2 ν)] {u : Z × K → ℝ}
    (hu : Measurable u) : Measurable (slice ν u) := by
  apply measurable_dists
  intro w
  let g (z : Z) := ∫ k, (u (z,k) - w k)^2 ∂ν
  have hg : Measurable g := by
    have hm := (Lp.stronglyMeasurable w).measurable
    unfold g
    exact (show StronglyMeasurable (fun p => (u p - w p.2)^2) by
      fun_prop).integral_prod_right'.measurable
  let A := {z | MemLp (fun k => u (z,k)) 2 ν}
  classical
  have he : (fun z => dist (slice ν u z) w) = A.piecewise (fun z => Real.sqrt (g z))
      (fun _ => dist 0 w) := by
    ext z
    by_cases hz : z ∈ A
    · rw [Set.piecewise_eq_of_mem A _ _ hz]
      have hf : dist (slice ν u z) w ^ 2 = g z :=
        formula (slice_eq ν hz) (EventuallyEq.refl _ _)
      rw [← hf,Real.sqrt_sq dist_nonneg]
    rw [Set.piecewise_eq_of_notMem A _ _ hz, slice]
    change ¬ MemLp (fun k => u (z,k)) 2 ν at hz
    rw [dite_eq_right hz]
  rw [he]
  exact Measurable.piecewise (good_set ν hu) hg.sqrt measurable_const

end Katznelson.Lifting.Averaging
end
