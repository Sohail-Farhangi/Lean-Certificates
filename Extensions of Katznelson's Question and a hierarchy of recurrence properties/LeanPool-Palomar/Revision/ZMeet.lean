module
public import Revision.ZRecover
public import Revision.ZMany
public import Revision.ZHead

/-! A commuting family of projections induces only finitely many intersections on each finite relative module. -/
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

namespace Tile
theorem intersections (P : Tile Y H) (he : Transitive φ H) (hs : Stable Y H)
    {α : Type} (Q : α → Tile Y H) (hQ : ∀ i, (Q i).Central) :
    (Set.range (fun i => P.space ⊓ (Q i).space)).Finite := by
  obtain ⟨A,hA⟩ := Y.recover P.frame hs P.comm
  have := A.finite he
  let : InnerProductSpace.Core ℝ A.sol := φ.form A.sol
  let : NormedAddCommGroup A.sol := InnerProductSpace.Core.toNormedAddCommGroup (𝕜:=ℝ)
  let : InnerProductSpace ℝ A.sol := InnerProductSpace.ofCore (φ.form A.sol).toCore
  let T (i : α) := A.lift (Q i).local_op
  have ht : (Set.range T).Finite := by
    apply finitely_many
    · exact fun i x => Subtype.ext (funext fun k => (Q i).idem (x.val k))
    · exact fun i => A.sum_left _ (Q i).symm
    exact fun i j x => Subtype.ext (funext fun k =>
      (Q i).commute (hQ i) (Q j).local_op (Q j).symm (x.val k))
  have hh (i j : α) (h : T i = T j) (x : R) (hx : x ∈ P.space) :
      (Q i).op x = (Q j).op x := by
    have h0 : (Q i).op ∘ P.u = (Q j).op ∘ P.u :=
      congrArg (fun t : Module.End ℝ A.sol => (t ⟨P.u,hA⟩).val) h
    obtain ⟨a,ha,rfl⟩ := hx
    simp only [dotProduct,map_sum,(Q i).local_op.1 _ (ha _),(Q j).local_op.1 _ (ha _)]
    exact sum_congr rfl fun k _ => congrArg (a k * ·) (congrFun h0 k)
  classical
  let F (t : Set.range T) := P.space ⊓ (Q t.property.choose).space
  have : Finite (Set.range T) := ht
  apply (Set.finite_range F).subset
  rintro _ ⟨i,rfl⟩
  let a : Set.range T := ⟨T i,i,rfl⟩
  refine ⟨a,?_⟩
  ext x
  change (x ∈ P.space ∧ x ∈ (Q a.property.choose).space) ↔ x ∈ P.space ∧ x ∈ (Q i).space
  refine and_congr_right fun hx => ?_
  rw [← (Q _).fixed,← (Q i).fixed,hh _ i a.property.choose_spec x hx]
end Tile

end Katznelson.Lifting.Averaging.ZeroMean
end
