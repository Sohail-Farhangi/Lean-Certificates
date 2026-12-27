module
public import Revision.TTests
public import Revision.TGraphHit
public import Revision.TEscape
public import Revision.THits

/-! Simultaneously meeting all nil-Bohr and double-edge tests. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


variable {n : ℕ}

def Demands (c : State n) :=
  (∀ i d k L l, WordHit c i d k L (tiny l) (tiny l)) ∧
  (∀ i j : Fin n, i < j → ∀ d q, 2 ≤ q → ∀ l, EdgeHit c i j d q (tiny l))

theorem demands (n : ℕ) : ∀ᶠ c in genericF n, Demands c := by
  simp only [Demands,eventually_and,eventually_countable_forall]
  exact ⟨fun _ _ _ _ l => hit_generic _ _ _ _ (small l) (small l),
    fun _ _ h _ _ hq l => edge_generic h _ hq (small l)⟩

end Katznelson.Stack
end
