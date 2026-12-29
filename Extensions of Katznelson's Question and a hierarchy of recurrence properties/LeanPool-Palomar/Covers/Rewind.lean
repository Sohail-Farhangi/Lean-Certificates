module
public import Covers.Clamped
public import Covers.Device
public import Covers.PrefixTest

/-! Recompute the prefix from the base and a single incoming state at the cut. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Device
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Refreshing Belief

set_option synthInstance.maxSize 1024
variable {S : Set Profile} (D : Device S)

def ports (t : ℕ) (d : Dial) := (D.read t d,fill (D.F t) d)

def past (t : ℕ) (d : Deck) : Earlier :=
  (cut t d,fun j => D.ports j (cut t d j))

theorem past_cont (t : ℕ) : Continuous (D.past t) :=
  (cut_cont _).prodMk (continuous_pi fun j =>
    (((front_cont D.P D.A j).prodMk (fill_cont (D.F j))).comp
      ((continuous_apply j).comp (cut_cont t))))

theorem climb_row (t : ℕ) (x : D.X) (n j : ℕ) (h : j+n=t) :
    climb D.ps n j (D.past t (D.base x),D.row x t) = D.row x j := by
  induction n generalizing j with
  | zero => rw [climb,← h,Nat.add_zero]
  | succ n ih =>
    have ht : j < t := by omega
    rw [climb,ih (j+1) (by omega),D.update x j]
    simp only [past,cut,ite_eq_left ht]
    rfl

def outline (t : ℕ) (x : D.X) : Ambient S := truncate D.ps t (D.past t (D.base x),D.row x t)

theorem prefix_agrees {n t : ℕ} (ht : n ≤ t) (x : D.X) : agree n (D.outline t x) x.val := by
  intro j hj
  exact ⟨ite_eq_left (hj.trans_le ht),D.climb_row t x _ j (by omega)⟩

end Katznelson.Eleven.Device
end
