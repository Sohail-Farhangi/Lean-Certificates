module
public import Revision.Tube
public import Katznelson.Hopf
public import Katznelson.SpherePair
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Coded periodic orbits with open safety margins. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase
open Finset
open Set TopologicalSpace Filter Topology Spin Sphere CompactGrid MeasureTheory
open Sampler


structure Model where
  q : ℕ
  large : 2 ≤ q
  p : C(Spin,Spin)
  U : Set Ω
  op : IsOpen U
  ok : ∀ z, p ∘ run q z ∈ U

def Model.paint (A : Model) (x : Ω) : Ω := A.p ∘ x
def Model.draw (A : Model) (z : Spin) : Ω := A.paint (run A.q z)
theorem Model.paint_cont (A : Model) : Continuous A.paint :=
  continuous_pi fun i => A.p.continuous.comp (continuous_apply i)
theorem Model.draw_cont (A : Model) : Continuous A.draw :=
  A.paint_cont.comp (run_cont A.q)

theorem Model.shift_row (A : Model) (i : ℤ) (z : Spin) :
    σ i (A.draw z) = A.draw (rot (i • root A.q)*z) := by
  change A.paint (σ i (run A.q z)) = _
  rw [run_shift]
  rfl

def tests : ℕ → C(Ω,ℝ) := denseSeq _

theorem first_gap (z : Spin) : 1 < dist (run 4 z 1) (run 4 z 0) := by
  simp only [run,one_smul,zero_smul,Spin.rot_zero]
  rw [FiniteRotation.spin_right,Paper.coords_metric]
  have hc : Spin.z (rot (root 4)) = Complex.I := by
    simpa [Tower.quarter,show Spin.z 1 = 1 by rfl] using Spin.z_rot (root 4) 1
  rw [hc,show Spin.z 1 = 1 by rfl]
  rw [← Complex.normSq_eq_norm_sq]
  norm_num [Complex.normSq_apply]
  apply Real.lt_sqrt_of_sq_lt
  nlinarith [sq_nonneg ‖w (rot (root 4))-w 1‖]

def initial : Model where
  q := 4
  large := by decide
  p := ContinuousMap.id _
  U := {x | 1 < dist (x 1) (x 0)}
  op := isOpen_lt continuous_const ((continuous_apply 1).dist (continuous_apply 0))
  ok := first_gap

end Katznelson.ZeroCase
end
