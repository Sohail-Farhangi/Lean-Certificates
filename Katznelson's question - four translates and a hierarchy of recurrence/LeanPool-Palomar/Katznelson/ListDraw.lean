module
public import Katznelson.ListTargets

/-! Independent slots are full function spaces. Exchanging a single entry justifies each marginal bound even when test data depend on every other entry. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

variable {t : ℕ}

namespace Mesh

variable (M : Mesh t)

abbrev Draw := Slot t → Fin M.m

instance draw_nonempty : Nonempty M.Draw := ⟨fun _ => ⟨0,M.pos⟩⟩

def pick (x : M.Draw) (a : Slot t) := M.f (x a)

def refresh (s : Slot t) (x : M.Draw × Fin M.m) : M.Draw × Fin M.m :=
  (Function.update x.1 s x.2,x.1 s)

theorem draw_often (s : Slot t) {p : M.Draw → Prop} {r : ℝ}
    (h : ∀ x : M.Draw, Often r (fun i => p (Function.update x s i))) : Often r p := by
  have : Nonempty (Fin M.m) := ⟨⟨0,M.pos⟩⟩
  have hi : Function.Involutive (M.refresh s) := by
    rintro ⟨x,i⟩
    simp [refresh]
  exact exchange hi.toPerm h

def redraw (σ : Slot t → Equiv.Perm (Fin M.m)) : Equiv.Perm M.Draw where
  toFun x s := σ s (x s)
  invFun y s := (σ s).symm (y s)
  left_inv x := funext fun s => (σ s).symm_apply_apply (x s)
  right_inv y := funext fun s => (σ s).apply_symm_apply (y s)

def marks (u v : Slot t → Spin) (x : M.Draw) (s : Slot t) :=
  Pairing.twist (u s) (v s) (M.pick x s)

theorem align (u v u' v' : Slot t → Spin) :
    ∃ σ : Equiv.Perm M.Draw, Often (Fintype.card (Slot t) * (2*M.α)) (fun x =>
      ∀ s, dist (M.marks u v x s) (M.marks u' v' (σ x) s) < 2*M.δ) := by
  choose f hf using fun s => Pairing.pair M.pos M.law M.ha.le (u s) (v s) (u' s) (v' s)
  refine ⟨M.redraw f,simultaneous (fun s x =>
    dist (M.marks u v x s) (M.marks u' v' (M.redraw f x) s) < 2*M.δ) ?_⟩
  intro s
  apply M.draw_often s
  intro x
  have : Nonempty (Fin M.m) := ⟨⟨0,M.pos⟩⟩
  apply by_count
  intro C hC
  rw [Fintype.card_fin]
  apply hf s C
  intro i hi
  simpa [marks,pick,redraw] using hC i hi

end Mesh

end Katznelson.Refresh
end
