module
public import Revision.XDKSign

/-! Identification of the power band with the printed fractional-part interval, including both endpoints. -/
@[expose] public section
noncomputable section
namespace Katznelson.Steps.Bands
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace ComplexConjugate
open Lifting.Averaging Lifting.Averaging.Walsh Lifting.Averaging.Weight

theorem quarter (x : ℝ) :
    (1:ℝ)/4 ≤ ‖(x : UnitAddCircle)‖ ↔ Int.fract x ∈ Set.Icc (1/4 : ℝ) (3/4) := by
  rw [UnitAddCircle.norm_eq,round_eq,Set.mem_Icc,Int.fract]
  have hl := Int.floor_le x
  have hu := Int.lt_floor_add_one x
  have hl' := Int.floor_le (x+1/2)
  have hu' := Int.lt_floor_add_one (x+1/2)
  have ha : ⌊x⌋ ≤ ⌊x+1/2⌋ := Int.floor_mono (by linarith)
  have hb : ⌊x+1/2⌋ ≤ ⌊x⌋ + 1 := by
    have he : (⌊x+1/2⌋:ℝ) < ((⌊x⌋+2:ℤ):ℝ) := by push_cast; linarith
    have hb' : ⌊x+1/2⌋ < ⌊x⌋+2 := by exact_mod_cast he
    omega
  rcases show ⌊x+1/2⌋ = ⌊x⌋ ∨ ⌊x+1/2⌋ = ⌊x⌋+1 by omega with he|he
  · rw [he,abs_of_nonneg (by linarith)]
    rw [he] at hu'
    constructor
    · intro h; exact ⟨by linarith,by linarith⟩
    · rintro ⟨h1,h2⟩; linarith
  · rw [he] at hl' ⊢
    push_cast at hl' ⊢
    rw [abs_of_nonpos (by linarith)]
    constructor
    · intro h; exact ⟨by linarith,by linarith⟩
    · rintro ⟨h1,h2⟩; linarith

theorem mem_iff (k : ℕ) (α : ℝ) (n : ℕ) :
    n ∈ band k α ↔ 0 < n ∧ Int.fract ((n:ℝ)^k*α) ∈ Set.Icc (1/4:ℝ) (3/4) := by
  simp only [band,mem_ofPred_eq,quarter]

end Katznelson.Steps.Bands
end
