module

public import PCoeff.DefectClash
public import PCoeff.DefectSeek

/-! # A comparison at another time can change only where commutation fails -/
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


omit [IsFiniteMeasure μ] [MeasurableEq X] in
theorem same (hc : p ∉ clash W d h) :
    W.H.move d p ∈ miss W g h ↔ p ∈ miss W g h := by
  have hh : W.V.move h (W.H.move d p) = W.H.move d (W.V.move h p) := not_not.mp hc
  have he : W.H.move g (W.H.move d p) = W.H.move d (W.H.move g p) := by
    rw [← W.H.add,add_comm,W.H.add]
  simp only [miss,mem_ofPred_eq,hh,he,Ne,(W.H.move d).injective.eq_iff]

def spoiled (W : Axes μ) (d h : ℝ) (n : ℕ) :=
  ⋃ j ∈ Finset.range n, W.H.move (j*d) ⁻¹' clash W d h

omit [IsFiniteMeasure μ] in
theorem measurable_spoiled (W : Axes μ) (d h : ℝ) (n : ℕ) :
    MeasurableSet (spoiled W d h n) :=
  (Finset.range n).measurableSet_biUnion fun _ _ ↦
    (clash_meas W _ _).preimage (W.hor _).measurable

end Beam
end Defect
end PMix.Fixed
