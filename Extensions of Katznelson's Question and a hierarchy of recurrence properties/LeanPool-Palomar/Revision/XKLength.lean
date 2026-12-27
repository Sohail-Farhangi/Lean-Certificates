module
public import Revision.XKTower

/-! The closed commutator levels form a descending sequence of normal subgroups. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression

variable {G : Type} [TopologicalSpace G] [Group G]

def levels (G : Type) [TopologicalSpace G] [Group G] (n : ℕ) : Subgroup G where
  carrier := {p | Deep n p}
  one_mem' := by
    cases n with
    | zero => trivial
    | succ n => exact fun _ _ _ => one_mem _
  mul_mem' := by
    cases n with
    | zero => exact fun _ _ => trivial
    | succ n => exact fun h h' H hc hh => H.mul_mem (h H hc hh) (h' H hc hh)
  inv_mem' := by
    cases n with
    | zero => exact fun _ => trivial
    | succ n => exact fun h H hc hh => H.inv_mem (h H hc hh)

theorem levels_closed (k : ℕ) : IsClosed (levels G k : Set G) := by
  cases k with
  | zero =>
    have : levels G 0 = ⊤ := top_unique fun _ _ => trivial
    simp [this]
  | succ n =>
    change IsClosed {p : G | Deep (n+1) p}
    simp only [Deep,Set.ofPred_forall]
    exact isClosed_iInter fun H => isClosed_iInter fun hc => isClosed_iInter fun _ => hc

theorem reduceLevel (i : ℕ) : levels G (i+1) ≤ levels G i := by
  induction i with
  | zero => exact fun _ _ => trivial
  | succ i ih =>
    intro p hp
    exact hp _ (levels_closed _) (fun a ha b => deeper (n:=i) (ih ha) b)

instance (i : ℕ) : (levels G i).Normal :=
  conjugates fun _ ha b => reduceLevel i (deeper (n:=i) ha b)


end Katznelson.RightGroup
end
