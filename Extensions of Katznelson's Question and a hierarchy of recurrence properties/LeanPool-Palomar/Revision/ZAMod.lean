module
public import Revision.ZAResidue

/-! A finite choice of representatives works for any nonzero coefficient, including negative values. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Polynomial Degree
abbrev Reps (c : ℤ) := ↥(Set.Ico (0:ℤ) |c|)

theorem reps {c : ℤ} (hc : c ≠ 0) (a : ℤ) :
    ∃ j : Reps c, ∃ l : ℤ, a - j.val = c*l := by
  refine ⟨⟨a % c,Int.emod_nonneg _ hc,?_⟩,a / c,?_⟩
  · exact Int.emod_lt_abs _ hc
  change a - a % c = _
  have := Int.emod_add_mul_ediv a c
  omega

theorem reps_finite (c : ℤ) : Finite (Reps c) :=
  Set.finite_Ico 0 |c|

theorem reps_ne {c : ℤ} (hc : c ≠ 0) : Nonempty (Reps c) :=
  ⟨⟨0,le_rfl,abs_pos.mpr hc⟩⟩

end Katznelson.Lifting.Averaging.ZeroMean
end
