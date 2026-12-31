module

public import PCoeff.TapeEvent

/-! # Stationarity on a common enlarged block -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Tape
open Pressure
variable {ι : Type} {j n m : ℕ} {l i : ℤ}

variable [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
  {μ : Measure (Path ι)} [IsProbabilityMeasure μ]


theorem event_sum (μ : Measure (Path ι)) [IsProbabilityMeasure μ]
    (l : ℤ) (E : Set (Word ι n)) :
    μ.real (event l E) = ∑' w : E, μ.real (letterAt l w.val) := by
  have he : event l E = ⋃ w : E, letterAt l w.val := by
    ext ξ
    exact ⟨fun h ↦ Set.mem_iUnion.mpr ⟨⟨_,h⟩,rfl⟩,
      fun h ↦ by
        obtain ⟨w,hw⟩ := Set.mem_iUnion.mp h
        change part ξ l n = w.val at hw
        change part ξ l n ∈ E
        exact Set.mem_of_eq_of_mem hw w.property⟩
  have hd : Pairwise (Function.onFun Disjoint (fun w : E ↦ letterAt l w.val)) :=
    fun _ _ h ↦ Set.disjoint_left.mpr fun ξ hu hv ↦ h
      (Subtype.ext ((show part ξ l n = _ from hu).symm.trans hv))
  rw [he,measureReal_def,measure_iUnion hd (fun _ ↦ meas_at _ _),
    ENNReal.tsum_toReal_eq (fun w : E ↦ measure_ne_top μ (letterAt l w.val))]
  rfl

def InvariantCore (μ : Measure (Path ι)) :=
  ∀ l i : ℤ, ∀ n : ℕ, l ≤ 0 → i ≤ 0 → 0 ≤ l+n → 0 ≤ i+n →
    ∀ w : Word ι n, μ.real (letterAt l w) = μ.real (letterAt i w)

end Tape
end PMix.Fixed
