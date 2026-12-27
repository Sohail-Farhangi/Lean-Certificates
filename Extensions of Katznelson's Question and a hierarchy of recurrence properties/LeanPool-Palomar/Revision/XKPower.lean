module
public import Revision.XKTower

/-! Products inherit the same filtration length. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression

variable {G I : Type} [Group G] [TopologicalSpace G]

def allAt (I : Type) (H : Subgroup G) : Subgroup (I → G) where
  carrier := {x | ∀ i, x i ∈ H}
  one_mem' := fun _ => one_mem _
  mul_mem' := fun hx hy i => H.mul_mem (hx i) (hy i)
  inv_mem' := fun hx i => H.inv_mem (hx i)

def Tower.power (S : Tower G) (I : Type) : Tower (I → G) where
  N k := allAt I (S.N k)
  begin' := by ext; simp [allAt,S.begin']
  step k := fun _ hx i => S.step k (hx i)
  closed k := by
    change IsClosed {x : I → G | ∀ i, x i ∈ S.N k}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => (S.closed k).preimage (continuous_apply i)
  descend k := fun _ ha b i => S.descend k _ (ha i) (b i)
  d := S.d
  end' := by
    apply le_bot_iff.mp
    intro f hf
    apply Subgroup.mem_bot.mpr
    ext i
    have hh : f i ∈ S.N S.d := hf i
    rwa [S.end',Subgroup.mem_bot] at hh


end Katznelson.RightGroup
end
