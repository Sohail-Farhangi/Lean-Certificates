module
public import Covers.FreeChange
public import Covers.Contrast

/-! The changed state is the original incoming state with new right factors. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Device
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Refreshing Belief

set_option synthInstance.maxSize 1024
variable {S : Set Profile} (D : Device S)

def fresh (t : ℕ) (x : D.X) :=
  start t (D.ps t) (D.read t (D.base x t)) (D.row x (t+1))

theorem fresh_prob (t : ℕ) (x : D.X) : prob (D.fresh t x) = Tempo.profile t x := by
  unfold Tempo.profile
  rw [D.update x t]
  rfl

theorem change_row (t : ℕ) (q : Dial) (hq : ∀ j < 4, q j = 0) (x : D.X) :
    D.row (D.change t q x) t = paint (fill (D.F t) (D.base x t + q)) (D.fresh t x) := by
  have ht : D.row (D.change t q x) (t+1) = D.row x (t+1) :=
    D.L.act_st (ha:=mod_valid t q) x le_rfl
  rw [D.update (D.change t q x) t,state,ht,D.change_base]
  simp only [stage,fresh,read,front,Pi.add_apply,hq 1 (by decide),hq 2 (by decide),
    hq 3 (by decide),add_zero]

theorem cut_orbit (t : ℕ) (x : D.X) {p : S} (hp : Tempo.profile t x = Law.point p) :
    ∃ u : Locks, ∀ q : Dial, (∀ j < 4, q j = 0) →
      D.outline t (D.change t q x) =
      truncate D.ps t (D.past t (D.base x),paint (u * fill (D.F t) (D.base x t + q))
        (bare (Law.point p))) := by
  obtain ⟨u,hu⟩ := all_spins (D.fresh t x)
  refine ⟨u,fun q hq => ?_⟩
  rw [outline,change_past,change_row _ _ _ hq,hu,fresh_prob,hp]

end Katznelson.Eleven.Device
end
