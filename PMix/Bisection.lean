module

public import PMix.Consequences
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.MetricSpace.Lipschitz

/-! Bisection of measurable tests for the common rigidity sequence.
No partition theorem is needed: a single cut in the original interval suffices. -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace PMix

theorem bisect (A : Set ℝ) (hA : MeasurableSet A) :
    ∃ C D : Set ℝ, MeasurableSet C ∧ MeasurableSet D ∧ Disjoint C D ∧
      C ∪ D = A ∧ μ.real C = μ.real A / 2 ∧ μ.real D = μ.real A / 2 := by
  let f (t : ℝ) := μ.real (A ∩ Iio t)
  have hd {x y : ℝ} (h : y ≤ x) : dist (f x) (f y) ≤ dist x y := by
    have hs : A ∩ Iio y ⊆ A ∩ Iio x := inter_subset_inter_right A (Iio_subset_Iio h)
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
        (show f y ≤ f x from measureReal_mono hs)), abs_of_nonneg (sub_nonneg.mpr h)]
    calc
      f x - f y ≤ μ.real ((A ∩ Iio x) \ (A ∩ Iio y)) := le_measureReal_sdiff
      _ ≤ μ.real (Ico y x) := by
        refine measureReal_mono ?_
        intro t ht
        exact ⟨not_lt.mp (fun hty ↦ ht.2 ⟨ht.1.1, hty⟩), ht.1.2⟩
      _ ≤ volume.real (Ico y x) :=
        ENNReal.toReal_mono (by simp [Real.volume_Ico]) (Measure.restrict_apply_le _ _)
      _ = x - y := Real.volume_real_Ico_of_le h
  have hf : LipschitzWith 1 f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul]
    rcases le_total y x with h | h
    · exact hd h
    · rw [dist_comm, dist_comm x]
      exact hd h
  have h0 : f 0 = 0 := by
    have hE : (A ∩ Iio (0 : ℝ)) ∩ Ico 0 1 = ∅ := by
      exact eq_empty_of_forall_notMem (fun _ h ↦ h.1.2.not_ge h.2.1)
    simp [f, measureReal_def, μ, Measure.restrict_apply' measurableSet_Ico, hE]
  have h1 : f 1 = μ.real A := by
    have hE : (A ∩ Iio (1 : ℝ)) ∩ Ico 0 1 = A ∩ Ico 0 1 := by
      ext t
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.2⟩, h.2⟩⟩
    simp only [f, measureReal_def, μ, Measure.restrict_apply' measurableSet_Ico, hE]
  have hm : 0 ≤ μ.real A := measureReal_nonneg
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc zero_le_one hf.continuous.continuousOn
    (show μ.real A / 2 ∈ Icc (f 0) (f 1) by rw [h0, h1]; exact ⟨by linarith, by linarith⟩)
  let C := A ∩ Iio t
  have hC : MeasurableSet C := hA.inter measurableSet_Iio
  have hCA : C ⊆ A := inter_subset_left
  refine ⟨C, A \ C, hC, hA.diff hC, disjoint_sdiff_right, union_sdiff_cancel hCA, ht, ?_⟩
  rw [measureReal_sdiff hCA hC, show μ.real C = μ.real A / 2 from ht]
  ring

end PMix
