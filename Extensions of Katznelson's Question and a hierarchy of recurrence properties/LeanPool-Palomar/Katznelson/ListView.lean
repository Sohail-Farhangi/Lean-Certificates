module
public import Katznelson.ListAttic

/-! Finite cylinder data for continuous tests: color, a square of profile entries, and the first low digits. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

def snapshot (t : ℕ) (x : Letter V) :
    Roof.Clip t × (∀ i : Fin t, Fin (V i.val)) :=
  ((x.1,fun i => key t (x.2.1 i.val)),fun i => x.2.2 i.val)

theorem snap_cont (t : ℕ) : Continuous (snapshot t) := by
  unfold snapshot key
  fun_prop

def Agree (t : ℕ) (x y : Stream V) :=
  ∀ z ∈ window t, snapshot t (x z) = snapshot t (y z)

theorem snap_iff {t : ℕ} {x y : Letter V} :
    snapshot t x = snapshot t y ↔ x.1 = y.1 ∧
      (∀ i < t, ∀ k < t, x.2.1 i k = y.2.1 i k) ∧ ∀ i < t, x.2.2 i = y.2.2 i := by
  simp only [snapshot,key,Prod.mk.injEq,funext_iff,Fin.forall_iff,and_assoc]

end Katznelson.Refresh
end
