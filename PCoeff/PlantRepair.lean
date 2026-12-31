module

public import PCoeff.PlantSurvive

/-! # Changing a tape on a null set to enforce all the tests everywhere -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

open MeasureTheory.Measure Module
namespace Radial
variable {d : ℕ}

open Real Pressure PMix.Tree
open scoped Classical
namespace Plant
variable {α ι : Type} [Fintype ι] {G : Gauge α} {p ε : ℝ} {n : ℕ}


theorem repair {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {W : Ω → Prop} (h : ∀ᵐ ω ∂ν, W ω) :
    ∃ g : Ω → Ω, Measurable g ∧ g =ᵐ[ν] id ∧ ∀ ω, W (g ω) := by
  obtain ⟨u,hu⟩ := h.exists
  obtain ⟨t,ht,hmt,h0⟩ := exists_measurable_superset_of_null h
  refine ⟨t.piecewise (fun _ ↦ u) id,measurable_const.piecewise hmt measurable_id,?_,?_⟩
  · filter_upwards [show ∀ᵐ ω ∂ν, ω ∉ t by rw [ae_iff]; simp only [not_not]; exact h0] with ω hω
    exact Set.piecewise_eq_of_notMem _ _ _ hω
  intro ω
  by_cases he : ω ∈ t
  · simpa only [Set.piecewise_eq_of_mem _ _ _ he] using hu
  rw [Set.piecewise_eq_of_notMem _ _ _ he]
  exact of_not_not (fun hn ↦ he (ht hn))

end Plant


end Radial

end PMix.Fixed
