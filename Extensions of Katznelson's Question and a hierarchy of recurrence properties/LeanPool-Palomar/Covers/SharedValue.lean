module
public import Covers.Rewind
public import Covers.BadSet

/-! A reference value using only the common profile and the base. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Device
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Refreshing Belief

set_option synthInstance.maxSize 1024
variable {S : Set Profile} (D : Device S)

variable (t : ℕ) (s : Grid) (f : C(Ambient S,ℝ)) (p : S)

def shared (d : Deck) := s.view (D.F t) (test D.ps t f (D.past t d,Law.point p)) (d t) 1

theorem shared_cont : Continuous (D.shared t s f p) := by
  unfold shared Grid.view avg
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  exact (test_cont D.ps t f).comp (f:=fun d : Deck => ((D.past t d,Law.point p),
    (1:Locks) * fill (D.F t) (d t + s.q i)))
    (((D.past_cont t).prodMk continuous_const).prodMk
      (continuous_const.mul ((fill_cont _).comp ((continuous_apply _).add continuous_const))))

theorem shared_bound (d : Deck) : |D.shared t s f p d| ≤ ‖f‖ :=
  avg_bounded fun _ => (Real.norm_eq_abs _).symm.le.trans (f.norm_coe_le_norm _)

end Katznelson.Eleven.Device
end
