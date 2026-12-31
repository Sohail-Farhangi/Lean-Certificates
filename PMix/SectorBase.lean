module

public import PMix.SectorGrid

/-! # Reading periods from horizontal returns to a common base -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
variable {X Γ L : Type*} {g : Γ → X → X} {d : ℕ} [Field L]

namespace Grid
variable (B : Grid L g d)

theorem transport {x : X} {v : L × L} (u : L × L)
    (h : v ∈ B.periods (B.shift u x)) : v ∈ B.periods x := by
  have hf := chain h (B.add u v x)
  rw [add_comm] at hf
  have he := chain hf (back (B.add v u x))
  have ht := (B.act u).symm.push B.moves he
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply] at ht
  exact ht

theorem loop {y : X} {a b : L} (h : B.H.shift a (B.V.shift b y) = y) :
    (a,b) ∈ B.periods y := by
  have h' := B.boxes a b y
  rw [h] at h'
  exact h'

theorem base {x : X} {a b : L} (u w : L)
    (h : B.H.shift a (B.V.shift b (B.H.shift w (B.V.shift u x))) =
      B.H.shift w (B.V.shift u x)) : (a,b) ∈ B.periods x := by
  apply B.transport (0,u)
  apply B.transport (w,0)
  simp only [shift,Equiv.trans_apply,B.H.zero,B.V.zero]
  exact B.loop h

end Grid
end PMix.Sectors
