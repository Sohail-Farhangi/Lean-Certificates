module
public import Covers.Clamped
public import Covers.DenseInt
public import Covers.FreeChange

/-! A single choice of phase curves, independent of the invariant law, revisits each test infinitely often. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Refreshing
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Stages Spin Finset
open Loom Routing Belief
variable {S : Set Profile}

set_option synthInstance.maxSize 1024

theorem ambient_metric : MetrizableSpace (Ambient S) := by
  let _ : MetrizableSpace (State S) := state_metric
  infer_instance

def obs (S : Set Profile) : ℕ → C(Ambient S,ℝ) := by
  let _ : MetrizableSpace (Ambient S) := ambient_metric
  exact denseSeq _

def tol (t : ℕ) := (1 : ℝ) / (t+1)

theorem tol_pos (t : ℕ) : 0 < tol t := by unfold tol; positivity

theorem tol_lim : Tendsto tol atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def NormedTests (P : Answer.Choice S) (F : Install) :=
  ∀ t, ∃ s : Grid, Scrubs (F t) s (test P t (obs S (ask t))) (tol t)

theorem install (P : Answer.Choice S) : ∃ F : Install, NormedTests P F :=
  Classical.axiomOfChoice (fun t => grid_test P t (obs S (ask t)) (tol_pos t))

theorem agree_law {D : Device S} {μ ν : ProbabilityMeasure D.X}
    (hh : ∀ k, (∫ x, obs S k x.val ∂(μ:Measure D.X)) = ∫ x, obs S k x.val ∂(ν:Measure D.X)) :
    μ = ν := by
  let _ : MetrizableSpace (Ambient S) := ambient_metric
  exact determined (k:=fun x : D.X => (x.val : Ambient S)) continuous_subtype_val
    Subtype.val_injective hh

end Katznelson.Eleven.Refreshing
end
