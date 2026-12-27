module
public import Revision.ACommon

/-! A common group element supplies a.e. convergence on one sequence of powers. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
variable {Z P : Plane} {K : Type} [Group K] [MetricSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K] {ν : Measure K}
  [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
namespace Bundle
variable (p : Bundle Z P ν) (x : P.H)

open Spectral

theorem iterate {g k : K} {w : Pair → Lp ℝ 2 ν} (hk : ∀ a,
    (regular ν).A g ((regular ν).A k (w a)) = (regular ν).A k (w (a+b 1))) (n : ℕ) :
    (regular ν).A (g^n) ((regular ν).A k (w 0)) = (regular ν).A k (w (b n)) := by
  induction n with
  | zero => rw [pow_zero,(regular ν).one,Nat.cast_zero,b_zero]
  | succ n ih =>
    rw [pow_succ',(regular ν).mul,ih,hk,Nat.cast_succ,b_add]

theorem rotate_limit {g : K} {w : Pair → Lp ℝ 2 ν} (h : rotates g w)
    {n : ℕ → ℕ} (hg : Tendsto (fun i => g ^ (n i+1)) atTop (𝓝 1)) :
    Tendsto (fun i => w (b 1+b (n i))) atTop (𝓝 (w 0)) := by
  obtain ⟨k,hk⟩ := h
  have ht := (((regular ν).cont ((regular ν).A k (w 0))).tendsto _).comp hg
  have h' := (((regular ν).A k⁻¹).continuous.tendsto _).comp ht
  have hh (x : Lp ℝ 2 ν) : (regular ν).A k⁻¹ ((regular ν).A k x) = x := by
    rw [← (regular ν).mul,inv_mul_cancel,(regular ν).one]
  simpa only [comp_def,(regular ν).one,iterate hk,hh,Nat.cast_succ,b_add,
    add_comm (b 1)] using h'

end Bundle

end Katznelson.Lifting.Averaging
end
