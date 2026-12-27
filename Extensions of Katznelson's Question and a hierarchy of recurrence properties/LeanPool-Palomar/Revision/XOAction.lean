module
public import Revision.YQShear

/-! §1.5. A factor identity for one step suffices modulo null sets. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.One
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Reduction
variable {Z Y : Process} {K : Type} [MetricSpace K] [CompactSpace K] [Group K]
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]

omit [MetricSpace K] [CompactSpace K] [IsTopologicalGroup K] [BorelSpace K] in
theorem skew_zero (a : Raw Z K) (x : Z.Y × K) : skew Z a.c 0 x = x := by
  have h := a.add 0 0 x.1
  rw [zero_add, Z.zero] at h
  have he : a.c 0 x.1 = 1 := mul_right_cancel (h.symm.trans (one_mul _).symm)
  simp only [skew, Z.zero, he, one_mul]

omit [MetricSpace K] [CompactSpace K] [IsTopologicalGroup K] [BorelSpace K] in
theorem skew_sum (a : Raw Z K) (i j : ℤ) (x : Z.Y × K) :
    skew Z a.c (i+j) x = skew Z a.c i (skew Z a.c j x) := by
  simp only [skew, Z.add, a.add, mul_assoc]

theorem all_times (a : Raw Z K) (ν : Measure K) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] (π : Z.Y × K → Y.Y)
    (he : ∀ᵐ x ∂Z.μ.prod ν, π (skew Z a.c 1 x) = Y.R 1 (π x)) (t : ℤ) :
    ∀ᵐ x ∂Z.μ.prod ν, π (skew Z a.c t x) = Y.R t (π x) := by
  let P (i : ℤ) := ∀ᵐ x ∂Z.μ.prod ν, π (skew Z a.c i x) = Y.R i (π x)
  have comp {i j : ℤ} (hi : P i) (hj : P j) : P (i+j) := by
    filter_upwards [(Fibres.step_mp a ν j).quasiMeasurePreserving.ae hi, hj] with x hx h
    rw [skew_sum, hx, h, Y.add]
  have inv : P (-1) := by
    filter_upwards [(Fibres.step_mp a ν (-1)).quasiMeasurePreserving.ae he] with x hx
    rw [← skew_sum,add_neg_cancel,skew_zero] at hx
    exact ((congrArg (Y.R (-1)) hx).trans (by rw [← Y.add, neg_add_cancel,Y.zero])).symm
  induction t using Int.induction_on with
  | zero => exact Eventually.of_forall fun x => by rw [skew_zero,Y.zero]
  | succ i h => exact comp h he
  | pred i h => rw [sub_eq_add_neg]; exact comp h inv

end Katznelson.Lifting.One
end
