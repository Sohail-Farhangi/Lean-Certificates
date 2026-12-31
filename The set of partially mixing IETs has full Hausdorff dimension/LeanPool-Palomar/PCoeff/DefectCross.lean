module

public import PCoeff.DefectCollar
public import PCoeff.DefectPropagate

/-! # Columns and rows supporting a defect -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Sectors
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X]
  {μ : Measure X} [IsFiniteMeasure μ] {s t x y K u : ℝ} {E F G : Set X}

namespace Box
variable {W : Axes μ} (B : Box W)


def columns (s t : ℝ) := {z | z ∈ Ico 0 B.a ∧ z+s ∈ Ico 0 B.a ∧ B.put (z,0) ∈ miss W s t}
def rows (s t : ℝ) := {z | z ∈ Ico 0 B.b ∧ z+t ∈ Ico 0 B.b ∧ B.put (0,z) ∈ miss W s t}

omit [MeasurableEq X] [IsFiniteMeasure μ]
theorem columns_lower (s t : ℝ) :
    B.columns s t ×ˢ Ico 0 B.b ⊆ B.pull (miss W s t) := by
  rintro ⟨x,y⟩ ⟨⟨hx,hx',hp⟩,hy⟩
  exact ⟨⟨hx,hy⟩,(B.column hx hx' hy).mpr hp⟩

theorem rows_lower (s t : ℝ) :
    Ico 0 B.a ×ˢ B.rows s t ⊆ B.pull (miss W s t) := by
  rintro ⟨x,y⟩ ⟨hx,hy,hy',hp⟩
  exact ⟨⟨hx,hy⟩,(B.row hx hy hy').mpr hp⟩

theorem cross (s t x y : ℝ) :
    B.pull (miss W s t ∩ miss W x y) ⊆
    (collar B.a s ∪ B.columns s t) ×ˢ (collar B.b y ∪ B.rows x y) := by
  rintro ⟨a,b⟩ ⟨⟨ha,hb⟩,h₁,h₂⟩
  constructor
  · refine or_iff_not_imp_left.mpr fun h ↦ ?_
    have h' := inside ha h
    exact ⟨ha,h',(B.column ha h' hb).mp h₁⟩
  refine or_iff_not_imp_left.mpr fun h ↦ ?_
  have h' := inside hb h
  exact ⟨hb,h',(B.row ha hb h').mp h₂⟩

theorem finite_pane : volume B.pane ≠ ∞ := by
  rw [pane,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ico,Real.volume_Ico]
  finiteness

end Box

end Defect

end PMix.Fixed
