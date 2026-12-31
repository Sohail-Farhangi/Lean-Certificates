module

public import PCoeff.DefectBox

/-! # Agreement propagates along full interior columns and rows -/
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


omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem column (hx : x ∈ Ico 0 B.a) (hx' : x+s ∈ Ico 0 B.a) (hy : y ∈ Ico 0 B.b) :
    B.put (x,y) ∈ miss W s t ↔ B.put (x,0) ∈ miss W s t := by
  have h₀ : (0:ℝ) ∈ Ico 0 B.b := ⟨le_rfl,B.hb⟩
  have he {z} (hz : z ∈ Ico 0 B.a) :
      W.V.move y (B.put (z,0)) = B.put (z,y) := by
    simpa using B.ver (t:=y) hz h₀ (by simpa using hy)
  simp only [miss,mem_ofPred_eq,B.hor hx hx' hy,B.hor hx hx' h₀]
  rw [← he hx,← he hx',← W.V.add,add_comm y t,W.V.add,Ne,(W.V.move y).injective.eq_iff]


omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem row (hx : x ∈ Ico 0 B.a) (hy : y ∈ Ico 0 B.b) (hy' : y+t ∈ Ico 0 B.b) :
    B.put (x,y) ∈ miss W s t ↔ B.put (0,y) ∈ miss W s t := by
  have h₀ : (0:ℝ) ∈ Ico 0 B.a := ⟨le_rfl,B.ha⟩
  have he {z} (hz : z ∈ Ico 0 B.b) :
      W.H.move x (B.put (0,z)) = B.put (x,z) := by
    simpa using B.hor (s:=x) h₀ (by simpa using hx) hz
  simp only [miss,mem_ofPred_eq,B.ver hx hy hy',B.ver h₀ hy hy']
  rw [← he hy,← he hy',← W.H.add,add_comm x s,W.H.add,Ne,(W.H.move x).injective.eq_iff]

end Box

end Defect

end PMix.Fixed
