module

public import PCoeff.BeamArrival
public import PCoeff.BarrierOutside

/-! # Consecutive vertical columns feed the controlled region -/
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


variable {N : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem immediate (Z : Floor W p x z d P) (hu : u ∈ Ico 0 (x i))
    (hy : y ∈ Ico 0 (height p z i)) :
    P (L p x i+u) y ∈ arrives W P p x z i N :=
  ⟨u,hu,y,hy,0,⟨le_rfl,mul_nonneg (Nat.cast_nonneg _) (Z.high i).le⟩,by rw [W.V.zero]⟩

omit [MeasurableEq X] [IsFiniteMeasure μ] in
theorem next (Z : Floor W p x z d P) (hu : u ∈ Ico 0 (x j))
    (hy : y ∈ Ico 0 (height p z j))
    (hi : R p x j+u ∈ piece p.top x i) (hh : height p z j-y ≤ N*height p z i) :
    P (L p x j+u) y ∈ arrives W P p x z i N := by
  have he : R p x j+u-L p x i ∈ Ico 0 (x i) := by
    change R p x j+u ∈ Ico (L p x i) (L p x i + x i) at hi
    exact ⟨sub_nonneg.mpr hi.1,by linarith only [hi.2]⟩

  refine ⟨_,he,0,⟨le_rfl,Z.high _⟩,height p z j-y,
    ⟨sub_nonneg.mpr hy.2.le,hh⟩,?_⟩
  rw [Z.up,add_sub_cancel,add_sub_cancel,height_roof,← Z.over j _ hu,add_zero]

end Beam
end Defect
end PMix.Fixed
