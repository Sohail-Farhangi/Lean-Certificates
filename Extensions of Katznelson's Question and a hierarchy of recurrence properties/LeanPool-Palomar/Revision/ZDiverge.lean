module
public import Revision.ZState

/-! A linear cost per sample defeats any fixed budget. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
theorem vanish_of_bessel (C D L : ℝ) (h : ∀ n : ℕ, ∀ t : ℝ,
    0 ≤ t^2 * C - (n:ℝ) * (2*t * D) + (n:ℝ) * L) : D = 0 := by
  by_contra hd
  let t := (L+1)/(2*D)
  have ht : 2*t*D = L+1 := by unfold t; field_simp
  obtain ⟨n,hn⟩ := exists_nat_gt (t^2 * C)
  have hh := h n t
  rw [ht] at hh
  linarith

end Katznelson.Lifting.Averaging.ZeroMean
end
