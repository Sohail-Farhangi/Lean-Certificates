module

public import PCoeff.DefectRoom

/-! # Traversing the upper half of the base band -/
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

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

variable (h : Room m x z d g) (Z : Floor W p x z d P)

omit [MeasurableEq X] [IsFiniteMeasure μ]
namespace Room
include h Z


theorem positive_line (hy : y ∈ Ico 0 (4*g)) : TraceLine W x P y := by
  apply line h.pos
  intro u hu
  obtain ⟨i,hi⟩ := Z.valid.top_cover hu
  have hx : u - L p x i ∈ Ico 0 (x i) := by
    rw [piece,mem_Ico] at hi
    unfold L
    exact ⟨sub_nonneg.mpr hi.1,by linarith only [hi.2]⟩
  refine ⟨L p x i,hi.1,?_,?_⟩
  · have ht : y ∈ Ico 0 (roof p z i) := ⟨hy.1,hy.2.trans_le (h.tall i)⟩
    have he := Z.along i 0 (u-L p x i) _ ⟨le_rfl,Z.widths _⟩ (by rwa [zero_add]) ht
    simpa only [add_zero,zero_add,show L p x i + (u-L p x i) = u by ring] using he
  by_cases hh : i = m.a
  · left; simp [L,hh,m.axis.2.2.1,position]
  refine Or.inr ⟨h.left i hh,Z.top i y ⟨hy.1,hy.2.trans_le (h.high i hh).1⟩ _ ⟨h.pos,le_rfl⟩⟩

end Room

end Defect

end PMix.Fixed
