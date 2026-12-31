module

public import PCoeff.BeamSame

/-! # Moving into a core of width at least one horizontal step -/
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


theorem rounds (hd : 0 < d) (ha : a ≤ g) (hl : g ≤ a+n*d) :
    ∃ m : ℕ, m ≤ n ∧ g ≤ a + m*d ∧ a + m*d < g+d := by
  let m := ⌈(g-a)/d⌉₊
  have he := Nat.le_ceil ((g-a)/d)
  have hh : (m:ℝ) < (g-a)/d+1 := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr ha) hd.le)
  refine ⟨m,Nat.ceil_le.mpr ((div_le_iff₀ hd).mpr (by linarith)),?_,?_⟩
  · linarith only [(div_le_iff₀ hd).mp (show (g-a)/d ≤ (m:ℝ) from he)]
  linarith only [mul_lt_mul_of_pos_right hh hd,div_mul_cancel₀ (g-a) hd.ne']

end Beam
end Defect
end PMix.Fixed
