module
public import Revision.XTTime

/-! Vanishing at zero without the interior shift need not even give a single return on a two-cycle. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Times
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Polynomial Averaging Drive
open Averaging.Positive
def bad (α : ℝ) (n : ℤ) := ⌊α * (n : ℝ)⌋ + ⌊-α * (n : ℝ)⌋

theorem bad_gp (α : ℝ) : GP (bad α) ∧ bad α 0 = 0 :=
  ⟨GP.add (floor_linear α) (floor_linear (-α)),by simp [bad]⟩

theorem bad_time {α : ℝ} (h : Irrational α) {n : ℤ} (hn : n ≠ 0) :
    bad α n = -1 := by
  let a := α * (n : ℝ)
  have hlo : (⌊a⌋ : ℝ) < a := lt_of_le_of_ne (Int.floor_le a) ((h.mul_intCast hn).ne_int _).symm
  have hh : ⌊-a⌋ = -⌊a⌋-1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith [Int.lt_floor_add_one a]
  unfold bad
  rw [neg_mul,hh]
  change ⌊a⌋ + _ = _
  ring

theorem misses [TopologicalSpace (ZMod 2)] [DiscreteTopology (ZMod 2)]
    {α : ℝ} (h : Irrational α) {n : ℤ} (hn : n ≠ 0) :
    ({0} : Set (ZMod 2)) ∩ (cycle 2 (bad α n)) ⁻¹' {0} = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨hx,hx'⟩
  have he := cycle_mod 2 x hx _ hx'
  rw [bad_time h hn] at he
  norm_num at he


end Katznelson.Lifting.Times
end
