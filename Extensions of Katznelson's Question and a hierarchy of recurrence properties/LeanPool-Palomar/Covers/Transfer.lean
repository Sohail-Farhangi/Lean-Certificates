module
public import Covers.Earlier
public import Covers.Recent

/-! Injection from the late bus and propagation to the primary output. -/
@[expose] public section
noncomputable section
namespace Katznelson.Watch
open Set Topology Filter Function Spin Iris Gears
open scoped Quaternion
open Filter

namespace Flow
variable {p : ℕ → Panel} {x y : Flow p} {n j : ℕ} {u : Option ℕ} {v : Socket}

variable {l : ℕ}


theorem Stroke.injected (ht : SameTail x y) (a : Stroke x y false v l)
    (h : Isolated x y v l)
    (hd : y.s l (bus (port v l)) = gear l * x.s l (bus (port v l))) :
    y.arm v.1 false v = tooth v.1 * x.arm v.1 false v := by
  cases l with
  | zero => exact (Nat.not_lt_zero _ a.longer).elim
  | succ m =>
    have hl : v.1 ≤ m := Nat.le_of_lt_succ a.longer
    apply advance hl (fun _ hu hu' => a.root _ hu (by omega))
      (fun _ _ _ ht' => h.ignore (by omega))
    have eq := a.unchanged ht h
    unfold arm branch
    rw [a.root _ hl (Nat.lt_succ_self _)]
    simp only [rest,Bool.false_eq_true,ite_false,eq,hd,splice_right]
    exact feed_turn _ _ _ _

theorem Stroke.publish (ht : SameTail x y) (a : Stroke x y false v l)
    (h : Isolated x y v l) (he : y.arm v.1 false v = tooth v.1 * x.arm v.1 false v) :
    y.s 0 none = gear 0 * x.s 0 none := by
  have still (w : Socket) (hw : w ≠ v) : y.arm w.1 false w = x.arm w.1 false w :=
    ht.still (a.other _ hw) (fun _ _ _ => h _ (fun hu => hw (port_eq hu).1) _)
  apply ht.route (u:=none) (i:=v.2) (Nat.zero_le _)
  · intro t _ hv
    funext b
    exact still ⟨t,b⟩ (fun eq => hv (congrArg Sigma.fst eq))
  · intro b hb
    exact still ⟨v.1,b⟩ (fun eq => hb (Fin.ext (congrArg (fun z : Socket => z.2.val) eq)))
  exact he

end Flow

end Katznelson.Watch
end
