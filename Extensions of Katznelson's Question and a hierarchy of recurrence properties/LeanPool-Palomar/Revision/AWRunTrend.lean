module
public import Revision.AWRun
public import Revision.AWUltra
public import Revision.AWSample

/-! An extended mean, obtained by taking an ultralimit of averages over auxiliary indices. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Weight Degree Clock
open scoped ComplexConjugate
namespace Walsh
namespace Run
variable (B : Run)

theorem stable (f : ℕ → ℤ → ℝ) (c : ℝ) (h : ∀ i t, |f i t| ≤ c) :
    Tendsto (fun i => (B.atI i).avg (fun t => f i (t+1)) - (B.atI i).avg (f i))
      along (𝓝 0) := by
  have ht : Tendsto B.m along atTop := (tendsto_atTop_mono B.large tendsto_id).mono_left down
  have hv : Tendsto (fun i => ((B.m i:ℝ)+1)⁻¹ * (c+c)) along (𝓝 0) := by
    simpa only [Function.comp_def,one_div,zero_mul] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp ht).mul_const (c+c)
  refine squeeze_zero_norm (fun i => ?_) hv
  rw [edge,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < ((B.m i:ℝ)+1)⁻¹)]
  exact mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add (h i _) (h i _))) (by positivity)

def law (M : Mean Key) := Mean.converge (fun i => sample M i (B.atI i))

theorem law_limit (M : Mean Key) {f : Key → ℝ} (hf : Bnd f) :
    Tendsto (fun i => (B.atI i).avg (fun t => M.E fun x => f (stamp i t x)))
      along (𝓝 ((B.law M).E f)) :=
  Mean.trend (fun i => sample M i (B.atI i)) hf

def drift (n : ℤ) (x : Key) := stamp (x 0).1 ((x 0).2+n) (tail x)

theorem drift_stamp (n : ℤ) (i : ℕ) (t : ℤ) (x : Key) :
    drift n (stamp i t x) = stamp i (t+n) x := rfl
end Run
end Walsh

end Katznelson.Lifting.Averaging
end
