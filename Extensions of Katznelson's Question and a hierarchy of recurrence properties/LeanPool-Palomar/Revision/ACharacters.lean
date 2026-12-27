module
public import Revision.AHits
public import Mathlib.Analysis.Fourier.AddCircleMulti

/-! Coordinate characters and their evaluation on integer orbits. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open UnitAddTorus
variable {d : Type} [Fintype d]

def angle (m : d → ℤ) (x : UnitAddTorus d) : Torus := ∑ i, m i • x i

theorem harmonic (m : d → ℤ) (x : UnitAddTorus d) :
    mFourier m x = ch 1 (angle m x) := by
  have h (s : Finset d) :
      ∏ i ∈ s, _root_.fourier (m i) (x i) = ch 1 (∑ i ∈ s, m i • x i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha,Finset.sum_insert ha,ch_add',ih]
      simp only [ch,one_smul,fourier_apply]
  exact h _

theorem harmonics_add (m : d → ℤ) (x y : UnitAddTorus d) :
    mFourier m (x+y) = mFourier m x * mFourier m y := by
  simp only [harmonic,angle,Pi.add_apply,smul_add,Finset.sum_add_distrib,ch_add']

theorem angle_int (m : d → ℤ) (x : UnitAddTorus d) (v : ℤ) :
    angle m (v • x) = v • angle m x := by
  simp only [angle,Pi.smul_apply,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

end Katznelson.Lifting.Averaging
end
