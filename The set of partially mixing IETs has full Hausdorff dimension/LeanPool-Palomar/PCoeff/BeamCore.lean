module

public import PCoeff.DefectCell
public import PCoeff.DefectClash

/-! # The primitive comparison holds on the entire common core of a tower -/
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


omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem inside (Z : Floor W p x z d P) (hu : u ∈ Ico 0 (x i))
    (hu' : u + p.jump x i ∈ Ico 0 (x i)) (hy : y ∈ Ico 0 (height p z i)) :
    P (L p x i+u) y ∉ miss W (p.jump x i) (height p z i) := by
  rw [height_roof] at hy ⊢
  simp only [miss,mem_ofPred_eq,not_not]
  rw [Z.along i _ _ _ hu hu' hy,Z.up,add_comm y,Z.over i _ hu]
  rw [show L p x i + (u+p.jump x i) = R p x i + u by unfold L R Rows.jump; ring]

omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem horizontal (Z : Floor W p x z d P) (hu : u ∈ Ico 0 (x i))
    (hy : y ∈ Ico 0 (height p z i)) :
    W.H.move u (P (L p x i) y) = P (L p x i+u) y := by
  have hn : (0:ℝ) ∈ Ico 0 (x i) := ⟨le_rfl,Z.widths _⟩
  rw [height_roof] at hy
  simpa using Z.along i 0 u y hn (by simpa using hu) hy

end Beam
end Defect
end PMix.Fixed
