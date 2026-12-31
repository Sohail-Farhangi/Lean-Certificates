module

public import PCoeff.BeamCover

/-! # Every bounded backward list of horizontal images stays in the tube -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}


namespace Beam
open PMix.Sectors
variable {n : ℕ} {h g c : ℝ} {hm : Measurable (Function.uncurry P)}


omit [IsFiniteMeasure μ] [MeasurableEq X] in
theorem strip (hu : u ∈ Ico 0 (x i)) (hy : y ∈ Ico 0 (height p z i))
    (Z : Floor W p x z d P) {j N : ℕ} (hj : j ≤ N) :
    W.H.move (j*(-g)) (P (L p x i+u) y) ∈ reach p x z P W i (N*|g|) := by

  have hh : |(j:ℝ)*(-g)| ≤ N*|g| := by
    rw [abs_mul,abs_neg,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) (abs_nonneg _)
  obtain ⟨h₁,h₂⟩ := abs_le.mp hh
  refine ⟨y,hy,u+j*(-g),⟨by linarith only [hu.1,h₁],by linarith only [hu.2,h₂]⟩,?_⟩
  rw [← horizontal Z hu hy,← W.H.add]

end Beam
end Defect
end PMix.Fixed
