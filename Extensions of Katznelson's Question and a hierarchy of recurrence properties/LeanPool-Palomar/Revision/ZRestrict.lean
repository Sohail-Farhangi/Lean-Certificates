module
public import Revision.ZLift
public import Revision.ZPseudo

/-! A single polynomial normalizes the given operator on every component of any solution. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Matrix
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R} {Y : Base φ} {H : Acts R}
variable {ι κ : Type} [Fintype ι] [Fintype κ]
open Polynomial
namespace Rule
variable (A : Rule Y H ι)
theorem restrict (he : Transitive φ H) {L : Module.End ℝ R}
    (h : Local Y H L) (hs : Symmetric φ L) (hp : ∀ x, 0 ≤ φ.m (L x*x)) :
    ∃ p : ℝ[X], ∀ x : A.sol, ∀ i : ι, L (aeval L p (L (aeval L p (x.val i)))) = L (x.val i) := by
  have := A.finite he
  let : InnerProductSpace.Core ℝ A.sol := φ.form A.sol
  let : NormedAddCommGroup A.sol := InnerProductSpace.Core.toNormedAddCommGroup (𝕜:=ℝ)
  let : InnerProductSpace ℝ A.sol := InnerProductSpace.ofCore (φ.form A.sol).toCore
  obtain ⟨p,hp'⟩ := pseudo (A.lift h) (A.sum_left h hs) (A.sum_pos h hp)
  refine ⟨p,fun x i => ?_⟩
  have ht (v : A.sol) : (A.lift h v).val i = L (v.val i) := rfl
  have hh := congrArg (fun v : A.sol => v.val i) (hp' x)
  simpa only [ht,lift_poly] using hh
end Rule

end Katznelson.Lifting.Averaging.ZeroMean
end
