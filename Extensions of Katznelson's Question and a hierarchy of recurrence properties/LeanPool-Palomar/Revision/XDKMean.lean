module
public import Revision.AWRunTrend
public import Revision.YDMean

/-! A translation-invariant interval mean with a length chosen after the recurrence bound. -/
@[expose] public section
noncomputable section
namespace Katznelson.Steps.Bands
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace ComplexConjugate
open Lifting.Averaging Lifting.Averaging.Walsh Lifting.Averaging.Weight

def lawAt (a : Weight) : Mean ℤ where
  E f := a.avg f
  const c := avg_const _ c
  add _ _ := a.avg_add _ _
  scale _ c := by
    simp only [avg,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  mono _ _ h := a.monotone (fun _ => h _)

def law (B : Run) := Mean.converge (fun i => lawAt (B.atI i))

theorem trend (B : Run) {f : ℤ → ℝ} (hf : Bnd f) :
    Tendsto (fun i => (B.atI i).avg f) along (𝓝 ((law B).E f)) :=
  Mean.trend (fun i => lawAt (B.atI i)) hf

theorem invariance (B : Run) {f : ℤ → ℝ} (hf : Bnd f) (h : ℕ) :
    (law B).E (fun t => f (t+h)) = (law B).E f := by
  obtain ⟨c,hc⟩ := hf
  induction h with
  | zero => simp
  | succ h ih =>
    have e := B.stable (fun _ t => f (t+h)) c (fun _ _ => hc _)
    simp only [add_right_comm _ (1:ℤ) (h:ℤ),add_assoc] at e
    rw [← ih]
    have u := trend B (f:=fun t => f (t+(h+1:ℤ))) ⟨c,fun _ => hc _⟩
    have v := trend B (f:=fun t => f (t+(h:ℤ))) ⟨c,fun _ => hc _⟩
    push_cast
    exact sub_eq_zero.mp (tendsto_nhds_unique (u.sub v) e)

end Katznelson.Steps.Bands
end
