module

public import PCoeff.BeamRate

/-! # Transporting a finite exceptional set along either coordinate direction -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace Defect
open PMix.Sectors
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]
  {μ : Measure X} [IsFiniteMeasure μ] {s t x y K u : ℝ} {E F G : Set X}

namespace Beam
variable {W : Axes μ} {a b d h g : ℝ} {m n : ℕ} {p : X}


def repeatSet (M : Motion X) (s : ℝ) (m : ℕ) (G : Set X) :=
  ⋃ j ∈ Finset.range (m+1), M.move (j*s) ⁻¹' G

omit [IsFiniteMeasure μ] [MeasurableEq X] in
theorem repeat_meas {M : Motion X} (he : ∀ s : ℝ, Measurable (M.move s))
    (hs : MeasurableSet G) (s : ℝ) (m : ℕ) :
    MeasurableSet (repeatSet M s m G) :=
  (Finset.range _).measurableSet_biUnion fun _ _ ↦ hs.preimage (he _)

omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem repeated {M : Motion X} (he : ∀ s : ℝ, MeasurePreserving (M.move s) μ μ)
    (hs : MeasurableSet G) (s : ℝ) (m : ℕ) :
    μ.real (repeatSet M s m G) ≤ (m+1)*μ.real G := by
  refine (measureReal_biUnion_finset_le _ (fun j : ℕ ↦ M.move (j*s) ⁻¹' G)).trans_eq ?_
  simp only [fun j ↦ (he (j*s)).measureReal_preimage hs.nullMeasurableSet,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

end Beam
end Defect
end PMix.Fixed
