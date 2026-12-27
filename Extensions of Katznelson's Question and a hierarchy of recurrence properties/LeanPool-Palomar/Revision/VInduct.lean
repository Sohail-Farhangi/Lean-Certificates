module
public import Revision.VStep
public import Revision.VBase

/-! The topological form of the graph induction for arbitrary finite-rank tests. -/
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

theorem rank_link {Y : Type} [MetricSpace Y] [CompactSpace Y]
    {m : ℕ} (hm : 0 < m) {S : System Y} (hY : RankLE m S) (i : Fin n)
    (hi : m ≤ i.val+1) (d : Token) :
    (c.2 (i,d),(1:E S)) ∈ links c.1 S := by
  induction m generalizing Y i d with
  | zero => omega
  | succ m ih =>
    have : Fact (Distal S) := ⟨rank_distal hY⟩
    rw [RankLE] at hY
    obtain ⟨Z,τ,_,_,T,π,hp,hZ⟩ := hY
    let _ := metrizableSpaceMetric Z
    by_cases hv : m = 0
    · subst m
      rw [RankLE] at hZ
      exact first_link (base_placement H i d) hp hZ
    let j : Fin n := ⟨m-1,by omega⟩
    have hj : j < i := show m-1 < i.val from by omega
    exact next_link (φ:=H.labels j) hp (fun b => ih (by omega) hZ j (by change m ≤ m-1+1; omega) b.toAdd)
      (H.pairs hj d)
end Loaded

end Katznelson.Stack
end
