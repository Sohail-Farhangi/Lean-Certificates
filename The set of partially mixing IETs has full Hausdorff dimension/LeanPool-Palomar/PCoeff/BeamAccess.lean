module

public import PCoeff.BeamRound

/-! # Uniform access to a half-open interval from either direction -/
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


theorem access (hd : 0 < d) (hg : g + d ≤ b)
    (hl : g ≤ a+n*d) (hr : a-n*d < b) :
    ∃ m : ℕ, m ≤ n ∧ (a + m*d ∈ Ico g b ∨ a + m*(-d) ∈ Ico g b) := by
  rcases le_total a g with h|h
  · obtain ⟨m,hm,ha,hb⟩ := rounds hd h hl
    exact ⟨m,hm,.inl ⟨ha,hb.trans_le hg⟩⟩
  rcases le_total g (a-n*d) with h'|h'
  · exact ⟨n,le_rfl,.inr (by rw [mul_neg,← sub_eq_add_neg]; exact ⟨h',hr⟩)⟩
  obtain ⟨m,hm,ha,hb⟩ := rounds (n:=n) hd h' (by linarith only [h])
  exact ⟨n-m,by omega,.inr (by rw [Nat.cast_sub hm,mul_neg,sub_mul]; constructor <;>
    linarith only [hg,ha,hb])⟩

end Beam
end Defect
end PMix.Fixed
