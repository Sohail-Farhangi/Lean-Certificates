module
public import Covers.Device

/-! Realizing comparable strips by changes of a finite set of torus ranks. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Device
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin

variable {S : Set Profile} (D : Device S)

variable {n : ℕ} {a : Deck}

def still (x : D.X) : Strip D.ps (D.keys (D.base x)) where
  c t := D.read t (D.base x t)
  z := D.row x
  eqn := D.update x

def changed (x : D.X) (ha : FiniteAt n a) (hq : ∀ t, quiet (a t)) :
    Strip D.ps (D.keys (D.base x)) where
  c t := D.read t (a t + D.base x t)
  z := D.row (D.L.act n a ha x)
  eqn t := by
    have h := D.update (D.L.act n a ha x) t
    rw [base,Loom.act_inp,Pi.add_apply,state,fill_eq _ _ (hq t)] at h
    exact h

theorem same (x : D.X) (ha : FiniteAt n a) (hq : ∀ t, quiet (a t)) :
    (D.still x).Same (D.changed x ha hq) ∧
    (D.changed x ha hq).c =ᶠ[atTop] (D.still x).c := by
  constructor
  · exact (eventually_ge_atTop n).mono fun _ ht => D.L.act_st (ha:=ha) x ht
  filter_upwards [eventually_ge_atTop n] with t ht
  change D.read t (a t + D.base x t) = D.read t (D.base x t)
  rw [ha _ ht,zero_add]

theorem seen (x : D.X) (ha : FiniteAt n a) (hq : ∀ t, quiet (a t)) :
    (D.changed x ha hq).view = D.eye ((D.L.ray n a).home x) := by
  rw [D.L.ray_eq ha]
  rfl

end Katznelson.Eleven.Device
end
