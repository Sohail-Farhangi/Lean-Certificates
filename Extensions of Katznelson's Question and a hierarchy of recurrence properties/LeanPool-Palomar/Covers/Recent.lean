module
public import Covers.GStroke

/-! The recent record rotates exactly its designated bus when one of its moving guards is full. -/
@[expose] public section
noncomputable section
namespace Katznelson.Watch
open Set Topology Filter Function Spin Iris Gears
open scoped Quaternion
open Filter

namespace Flow
variable {p : ℕ → Panel} {x y : Flow p} {n j : ℕ} {u : Option ℕ} {v : Socket}

theorem Stroke.recent {l : ℕ} (h : SameTail x y) (s : Stroke x y true v l)
    (hf : Full x true v l) (hn : n ≤ v.1) :
    y.s n (bus (block v.2)) = gear n * x.s n (bus (block v.2)) := by
  obtain ⟨t,ht,hl,hf⟩ := hf
  have hh := advance ht (fun j hj hj' => s.root j hj (hj'.trans hl)) (by simp)
    (arm_fill (s.root t ht hl) hf)

  apply h.route (u:=some (block v.2)) (i:=v.2) hn
  · intro r _ he
    funext b
    simp only [line,tap]
    split
    · have hw : (⟨r,b⟩ : Socket) ≠ v := fun hk => he (congrArg Sigma.fst hk)
      exact h.still (v:=⟨r,b⟩) (s.other _ hw) (by simp)
    rfl
  · intro b hb
    simp only [line,tap]
    split
    · have hw : (⟨v.1,b⟩ : Socket) ≠ v := by
        intro hk
        exact hb (Fin.ext (congrArg (fun z : Socket => z.2.val) hk))
      exact h.still (v:=⟨v.1,b⟩) (s.other _ hw) (by simp)
    rfl
  simpa only [line,tap,ite_true] using hh

end Flow

end Katznelson.Watch
end
