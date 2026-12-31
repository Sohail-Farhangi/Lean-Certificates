module

public import PMix.ObservationDiagonal
public import PMix.FavorableStage
public import Mathlib.SetTheory.Cardinal.Subfield

/-! # A countable coordinate field and an injective period map -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Figure
open PMix.Rauzy PMix.Sectors PMix.Wedge PMix.Window Set
open scoped Matrix


theorem manageable {s : Set ℝ} (hs : s.Countable) : Countable (Subfield.closure s) := by
  apply Cardinal.mk_le_aleph0_iff.mp
  exact (Subfield.cardinalMk_closure_le_max s).trans
    (max_le (Cardinal.le_aleph0_iff_set_countable.mpr hs) le_rfl)

theorem inj {k : ℕ} {r : Row k} (h : Independent r) : Function.Injective (Period.coord r) := by
  intro c d he
  have hh : Period.coord r (c-d) = 0 := by rw [map_sub,he,sub_self]
  have heq : r ⬝ᵥ integerRow (c-d) = 0 := by
    change (∑ i, (c-d) i • r i) = 0 at hh
    simpa [dotProduct,integerRow,zsmul_eq_mul,mul_comm] using hh
  have ht : integerRow (c-d) = 0 := by
    by_contra hn
    exact h _ ⟨_,rfl⟩ hn heq
  funext i
  have hi := congrFun ht i
  simpa [integerRow,sub_eq_zero] using hi

end PMix.Reversal.Figure
