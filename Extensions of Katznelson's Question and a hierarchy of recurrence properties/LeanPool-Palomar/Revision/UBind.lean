module
public import Revision.ULemma

/-! Realizing the graph selection test with the same schedules as the strictly ergodic construction. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain



open Lifting
variable {n : ℕ} {c : State n}
namespace Loaded
variable (H : Loaded c)

def labels (i : Fin n) : Multiplicative Token →* Motion (X n) where
  toFun a := c.2 (i,a.toAdd)
  map_mul' a b := H.hom i a.toAdd b.toAdd
  map_one' := by
    have he := H.hom i 0 0
    rw [add_zero] at he
    exact (mul_left_cancel (show c.2 (i,0) * 1 = c.2 (i,0) * c.2 (i,0)
      by rw [mul_one]; exact he)).symm

theorem pairs {i j : Fin n} (hij : i < j) (d : Token) :
    Pairs (H.labels i) (c.2 (j,d)) := by
  intro U hu q hq f
  obtain ⟨A,B,r,hh⟩ := H.high hij d hq hu
  let l := fun x => Multiplicative.ofAdd (leftCode A r x)
  let w := fun y => Multiplicative.ofAdd (rightCode A B r y)
  obtain ⟨a,b,hab,he⟩ := A.high (fun x => f (l x))
  obtain ⟨u,v,huv,hk⟩ := B.high (fun y => f (w y))
  exact ⟨l a,l b,w u,w v,he,hk,hh a b hab u v huv⟩
end Loaded

end Katznelson.Stack
end
