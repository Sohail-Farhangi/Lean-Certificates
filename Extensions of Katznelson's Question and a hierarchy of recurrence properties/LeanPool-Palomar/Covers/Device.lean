module
public import Covers.Drive
public import Covers.Diff

/-! Assembling a single compact system; the choice of refresh curves is still arbitrary. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Gears.UnitAt Routing Loom Stages Spin

variable {r : Specs} {S : Set Profile} {P : Plan S} {A : Factory r}

structure Device (S : Set Profile) where
  P : Plan S
  r : Specs
  A : Factory r
  F : Install

namespace Device
variable (D : Device S)

abbrev ps := choices D.P
abbrev read (t : ℕ) := front D.P D.A t
abbrev keys (x : Deck) := fun t => fill (D.F t) (x t)
abbrev state (t : ℕ) (d : Dial) (z : State S) :=
  Stages.stage t (D.ps t) (D.read t d,fill (D.F t) d) z

theorem state_cont (t : ℕ) : Continuous (uncurry (D.state t)) := by
  have h := (front_cont D.P D.A t).prodMk (fill_cont (D.F t))
  exact (stage_cont t (D.ps t)).comp (f:=fun x : Dial × State S =>
    ((D.read t x.1,fill (D.F t) x.1),x.2)) ((h.comp continuous_fst).prodMk continuous_snd)

def L : Loom where
  B _ := State S
  mt _ := state_metric
  ne _ := by
    let _ : Nonempty S := ⟨D.ps 0⟩
    infer_instance
  step := D.state
  cont := D.state_cont

abbrev X := D.L.Space
abbrev base := D.L.inp
abbrev row (x : D.X) : ℕ → State S := D.L.st x

def eye (x : D.X) := see (D.row x 0)

theorem base_cont : Continuous D.base := continuous_subtype_val.fst
theorem row_cont (t : ℕ) : Continuous (fun x => D.row x t) :=
  (continuous_apply t).comp continuous_subtype_val.snd

theorem eye_cont : Continuous D.eye := see_cont.comp (D.row_cont 0)

theorem update (x : D.X) (t : ℕ) :
    D.row x t = D.state t (D.base x t) (D.row x (t+1)) :=
  D.L.eqn x t

end Device

end Katznelson.Eleven
end
