module
public import Katznelson.ListWindow

/-! Exact average over all values of the randomizing digit, by a bijection of the index sets. No assumption of equal frequencies of rounded labels is used. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

attribute [local instance] streamTop

variable {S : Set Profile} (P : Plan S) {A : Fleet} (h : Ready A) {t : ℕ}
namespace Panel
variable (U : Panel A t)

abbrev DSlot (A : Fleet) (t : ℕ) := Fin ((deck A).F t)
abbrev Pos (A : Fleet) (t : ℕ) := Fin ((deck A).D A t)

theorem reindex (g : ℤ → ℝ) :
    E (fun d : DSlot A t => g d.val) =
      E (fun s : Shift A t => E (fun e : Extra => E (fun x : Hand t =>
        g (U.roof.index P h s x e)))) := by
  let f := fun d : DSlot A t => g d.val
  rw [← E_move (pack A t) f,E_prod]
  rw [← E_move (Equiv.addRight (-U.roof.bias P h))]
  apply Lists.congr
  intro s
  rw [E_prod]
  rw [E_swap (fun x e => f (pack A t (Equiv.addRight (-U.roof.bias P h) s,x,e)))]
  unfold Roof.index
  simp only [sub_eq_add_neg]
  rfl

def sample (f : Stream V → ℝ) (j : ℤ) :=
  E (fun d : DSlot A t => f (U.lineAt P h d.val j))

theorem express (f : Stream V → ℝ) (j : ℤ) :
    U.sample P h f j = E (fun s : Shift A t => E (fun e : Extra =>
      E (fun x : Hand t => f (U.drawAt P h s e j x)))) :=
  U.reindex P h (fun d => f (U.lineAt P h d j))

end Panel

end Katznelson.Refresh
end
