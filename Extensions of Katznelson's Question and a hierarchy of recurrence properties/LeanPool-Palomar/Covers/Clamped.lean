module
public import Covers.AllSpins
public import Covers.UniformGrid

/-! Uniform tests for the prefix below a cut. All earlier controls can be arbitrary. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Refreshing
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Stages Spin Finset
open Loom Routing Belief
variable {S : Set Profile}

set_option synthInstance.maxSize 1024

abbrev Ambient (S : Set Profile) := Deck × (ℕ → State S)
abbrev Earlier := Deck × (ℕ → Input)
abbrev Args (S : Set Profile) := Earlier × Law S

variable (P : Answer.Choice S)

def climb : ℕ → ℕ → Earlier × State S → State S
  | 0,_,x => x.2
  | n+1,j,x => stage j (P j) (x.1.2 j) (climb n (j+1) x)

set_option maxHeartbeats 700000 in
theorem climb_cont (n j : ℕ) : Continuous (climb P n j) := by
  induction n generalizing j with
  | zero => exact continuous_snd
  | succ n ih =>
    change Continuous (fun x : Earlier × State S => climb P (n+1) j x)
    simp only [climb]
    exact (stage_cont j (P j)).comp (f:=fun x : Earlier × State S => (x.1.2 j, climb P n (j+1) x))
      (((continuous_apply j).comp continuous_fst.snd).prodMk (ih (j+1)))

def truncate (t : ℕ) (x : Earlier × State S) : Ambient S :=
  (x.1.1,fun j => climb P (t-j) j x)

theorem truncate_cont (t : ℕ) : Continuous (truncate P t) :=
  continuous_fst.fst.prodMk (continuous_pi fun j => climb_cont P (t-j) j)

def test (t : ℕ) (f : C(Ambient S,ℝ)) (x : Args S) (k : Locks) :=
  f (truncate P t (x.1,paint k (bare x.2)))

theorem test_cont (t : ℕ) (f : C(Ambient S,ℝ)) : Continuous (uncurry (test P t f)) :=
  f.continuous.comp ((truncate_cont P t).comp
    (continuous_fst.fst.prodMk (paint_cont.comp
      (continuous_snd.prodMk (bare_cont.comp continuous_fst.snd)))))

theorem grid_test (t : ℕ) (f : C(Ambient S,ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∃ F : Refresh, ∃ s : Grid, Scrubs F s (test P t f) ε :=
  uniform_grid (test_cont P t f) he

end Katznelson.Eleven.Refreshing
end
