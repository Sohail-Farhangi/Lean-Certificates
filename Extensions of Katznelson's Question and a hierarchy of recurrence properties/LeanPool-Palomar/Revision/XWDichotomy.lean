module
public import Revision.XWDrift
public import Revision.XWBessel

/-! Scalar phase dichotomy for invariant laws on arbitrary arithmetic suborbits. An isolated periodic part is not assumed. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : System X} {r : ℤ}

theorem periodic_of_mass (h : Respects T μ r) (hr : 0 < r) {x : X}
    (hd : DenseRange (fun n => T n x)) {f : C(X,UnitAddCircle)} {d : ℕ}
    (hf : FiniteOrder d (read T x f)) (he : (∫ y, e (f y) ∂μ) ≠ 0) :
    Cycles (read T x f) := by
  induction d generalizing f with
  | zero => exact ⟨1,one_pos,fun i => (hf _).trans (hf i).symm⟩
  | succ d ih =>
    obtain ⟨i,j,hij,hn⟩ := overlap (μ:=μ) (fun i => move T (i*r) f) he
      (fun _ => sum_shift h _ _)
    let a := ((j : ℤ) - i)*r
    have ha : 0 < a := mul_pos (by omega) hr
    have hi : (∫ y, e (inc T a f y) ∂μ) ≠ 0 := by
      rw [show a = ((j : ℤ) - i)*r from rfl,inc_shift h]
      exact hn
    have hc := ih (f:=inc T a f) (by rw [read_diff]; exact hf a) hi
    rw [read_diff] at hc
    exact settle h hr hd (first_cycle hf ha hc) he


end Katznelson.Lifting.Averaging.Phase
end
