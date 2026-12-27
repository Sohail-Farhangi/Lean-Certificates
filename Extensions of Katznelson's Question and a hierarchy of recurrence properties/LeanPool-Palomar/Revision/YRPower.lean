module
public import Revision.ZMJStable
public import Revision.ABessel

/-! The input system as a real Hilbert-space representation, retaining complex-valued functions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.RationalPart
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Joining ZeroMean.Realized
variable {Z : Process} {J : Law Z}

def power (Z : Process) : Powers (Space Z) where
  A n := Lp.compMeasurePreservingₗᵢ ℝ _ (Z.mp n)
  zero x := by
    have he : Z.R 0 = id := funext Z.zero
    change Lp.compMeasurePreserving _ (Z.mp _) x = _
    simpa only [he] using! Lp.compMeasurePreserving_id_apply x
  add i j x := by
    have he : Z.R (i+j) = Z.R j ∘ Z.R i := funext fun y => by
      rw [add_comm,Z.add]; rfl
    change Lp.compMeasurePreserving _ (Z.mp _) x = _
    simpa only [he] using! Lp.compMeasurePreserving_comp_apply x (Z.mp j) (Z.mp i)

theorem power_ae (f : Space Z) (j : ℤ) : (power Z).A j f =ᵐ[Z.μ] f ∘ Z.R j :=
  Lp.coeFn_compMeasurePreserving f (Z.mp j)


end Katznelson.Lifting.Averaging.RationalPart
end
