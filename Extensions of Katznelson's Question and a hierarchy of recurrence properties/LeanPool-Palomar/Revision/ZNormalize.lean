module
public import Revision.ZSpan
public import Revision.ZRestrict
public import Revision.ZKernelPull

/-! Every solution can be replaced by a Parseval frame obeying exactly the same transformation rule and generating the same span over the base. -/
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
variable {A : Rule Y H ι}

theorem normalize (he : Transitive φ H) (hs : Stable Y H) {u : ι → R} (hu : u ∈ A.sol) :
    ∃ v ∈ A.sol, Y.Frame v ∧ Y.block v = Y.block u := by
  let L := Y.K u u
  have hl : Local Y H L := Y.localK hs hu hu
  have hsym : Symmetric φ L := Y.swap u u
  obtain ⟨p,hp⟩ := A.restrict he hl hsym (Y.energy u)
  let v := aeval L p ∘ u
  have hv := (hl.poly p).preserve hu
  have hsub : Y.block v ≤ Y.block u := Y.block_in v u (fun i => Y.poly_block _ (Y.in_block u i) p)
  have hf (i : ι) : Y.K v v (u i) = u i := by
    apply sub_eq_zero.mp
    apply Y.K_zero u ((Y.block u).sub_mem (hsub (Y.in_K v v (u i))) (Y.in_block u i))
    rw [map_sub,Y.new_kernel (hl.poly p) (hsym.poly p),sub_eq_zero]
    exact hp ⟨u,hu⟩ i
  have heq : Y.block v = Y.block u :=
    le_antisymm hsub (Y.block_in u v (fun i => by rw [← hf i]; exact Y.in_K v v _))
  exact ⟨v,hv,fun i => Y.test_block u (Y.localK hs hv hv) hf (hsub (Y.in_block _ _)),heq⟩
end Rule

end Katznelson.Lifting.Averaging.ZeroMean
end
