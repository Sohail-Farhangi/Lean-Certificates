module

public import PCoeff.DefectRoom

/-! # Traversing the lower half of the base band -/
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


theorem negative_line (hy : y ∈ Ico (-(4*g)) 0) : TraceLine W x P y := by
  apply line h.pos
  intro u hu
  have ht : u ∈ Ico 0 (spanLen p.bottom x) := by
    rw [spanLen_full Z.valid.2.1 (fun j ↦ (Z.valid.2.2 j).2)]
    exact hu
  obtain ⟨i,_,hi⟩ := piece_exists Z.valid.2.1 ht
  have hx : u - R p x i ∈ Ico 0 (x i) := by
    rw [piece,mem_Ico] at hi
    unfold R
    exact ⟨sub_nonneg.mpr hi.1,by linarith only [hi.2]⟩
  refine ⟨R p x i,hi.1,?_,?_⟩
  · have ht : y ∈ Ico (-roof p z i) 0 := ⟨(neg_le_neg (h.tall i)).trans hy.1,hy.2⟩
    have he := Z.toChart.bottom_along (i:=i) (s:=u-R p x i) ⟨le_rfl,Z.widths _⟩ (by rwa [zero_add]) ht
    simpa only [add_zero,zero_add,show R p x i + (u-R p x i) = u by ring] using he
  by_cases hh : i = m.b
  · left; simp [R,hh,m.axis.2.2.2,position]
  refine Or.inr ⟨h.right i hh,Z.bottom i y ⟨by linarith only [hy.1,h.deep i hh],hy.2⟩ _ ⟨h.pos,le_rfl⟩⟩

end Room

end Defect

end PMix.Fixed
