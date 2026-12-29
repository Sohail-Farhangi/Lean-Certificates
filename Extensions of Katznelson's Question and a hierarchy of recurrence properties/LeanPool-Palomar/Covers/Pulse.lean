module
public import Covers.DialClock

/-! Rankwise circle motions preserve all base laws and freeze the higher states. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)
open scoped ENNReal

open Belief Belief.Law
variable {B} {μ : ProbabilityMeasure D.X}

def pulse (t j : ℕ) (s : Torus) : Deck :=
  fun u i => if u = t ∧ i = j then s else 0

theorem pulse_bound (t j : ℕ) (s : Torus) : FiniteAt (t+1) (pulse t j s) :=
  fun _ h => funext fun _ => ite_eq_right fun he => (Nat.ne_of_gt h) he.1

def changeAt (D : Device S) (t j : ℕ) (s : Torus) (x : D.X) :=
  D.L.act (t+1) _ (pulse_bound t j s) x

theorem change_preserves (h : B.flow.InvariantLaw μ) (t j : ℕ) (s : Torus) :
    MeasurePreserving (changeAt D t j s) (μ:Measure D.X) μ :=
  B.E.stable h (g:=D.L.turn _ _ (pulse_bound t j s)) ⟨_,_,_,rfl⟩

theorem changed_base (t j : ℕ) (s : Torus) (x : D.X) (u i : ℕ) :
    D.base (changeAt D t j s x) u i = (if u = t ∧ i = j then s else 0) + D.base x u i := rfl

theorem changed_late (t j : ℕ) (s : Torus) (x : D.X) :
    D.row (changeAt D t j s x) (t+1) = D.row x (t+1) :=
  D.L.act_st (ha:=pulse_bound t j s) x le_rfl

def spill (D : Device S) (t : ℕ) : Set D.X :=
  {x | (summit (D.A t) (D.base x t 1)).tail ≠ 0}
def calm (D : Device S) (n : ℕ) : Set D.X := (⋃ t ≥ n, spill D t)ᶜ

theorem spill_open (t : ℕ) : IsOpen (spill D t) := by
  have hc : Continuous (fun x : D.X => D.base x t 1) :=
    (continuous_apply (1:ℕ)).comp ((continuous_apply t).comp D.base_cont)
  exact isOpen_ne_fun (Iris.Bud.tail_cont.comp
    (((Iris.fuse_cont _).comp (D.A t).hill_cont).comp hc)) continuous_const

theorem calm_closed (n : ℕ) : IsClosed (calm D n) :=
  (isOpen_iUnion (fun t => isOpen_iUnion (fun _ => spill_open t))).isClosed_compl

theorem calm_iff {n : ℕ} {x : D.X} :
    x ∈ calm D n ↔ ∀ t ≥ n, (summit (D.A t) (D.base x t 1)).tail = 0 := by
  simp [calm,spill]

end Katznelson.Eleven.Tempo
end
