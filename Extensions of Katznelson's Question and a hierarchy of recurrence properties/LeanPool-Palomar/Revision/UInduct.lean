module
public import Revision.UHeight

/-! The finite induction in Section 16.8 for the actual schedule and every slot. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain



open Lifting Expressions
variable {n : ℕ} {c : State n}
namespace Loaded
variable (H : Loaded c)
include H

theorem rank_good {Y : Process} {m : ℕ} (hY : Height m Y) (i : Fin n)
    (hi : m ≤ i.val+1) (d : Token) : Lifting.Good c.1 Y (c.2 (i,d)) := by
  induction m generalizing i d Y with
  | zero => exact point_good hY (base_placement H i d)
  | succ m ih =>
    obtain ⟨Z,hZ,hz,hs⟩ := hY
    by_cases hm : m = 0
    · subst m; exact hs.first hZ (base_placement H i d)
    let j : Fin n := ⟨m-1,by omega⟩
    have hj : j < i := show m-1 < i.val from by omega
    apply lemma16_2_graph hs hz _ (H.pairs hj d)
    intro b
    exact ih hZ j (by change m ≤ m-1+1; omega) b.toAdd

theorem rank_tests {Y : Process} (hY : RankAtMost n Y) (i : Fin n) (hi : i.val+1 = n) :
    Lifting.Good c.1 Y (c.2 (i,stop)) := by
  obtain ⟨m,hm,he⟩ := hY
  exact H.rank_good he i (by omega) _
end Loaded

end Katznelson.Stack
end
