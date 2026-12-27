module
public import Revision.TPair
public import Revision.TShear

/-! Choosing slots simultaneously fresh for finitely many tokens and metrically invisible. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


variable {n : ℕ}
theorem fresh (K : Finset (Item n)) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℕ, (∀ k ∈ K, ∀ z : Slot, r ≤ z.2 → k.2 z = 0) ∧
    ∀ x y : Pool, (∀ z : Slot, z.2 < r → x z = y z) → dist x y < ε := by
  obtain ⟨S,hS⟩ := window (fun i : Slot => fun x : Pool => x i) continuous_apply
    (fun _ _ h => funext h) he
  let T := S ∪ K.biUnion (fun k => k.2.support)
  have h (z : Slot) (hz : z ∈ T) : z.2 < T.sup Prod.snd + 1 := Nat.lt_succ_of_le (le_sup hz)
  refine ⟨T.sup Prod.snd + 1,fun k hk z hz => Finsupp.notMem_support_iff.mp ?_,
    fun x y hh => hS x y (fun z hz => hh z (h z (mem_union_left _ hz)))⟩
  exact fun hm => (h z (mem_union_right _ (mem_biUnion.mpr ⟨k,hk,hm⟩))).not_ge hz

end Katznelson.Stack
end
