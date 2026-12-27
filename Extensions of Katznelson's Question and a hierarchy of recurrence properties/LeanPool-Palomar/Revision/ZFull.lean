module
public import Revision.ZPack
public import Revision.ZHead

/-! Centered saturation of a matrix rule is a finite relative module, invariant under all local symmetric operators. -/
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
namespace Rule
theorem all_sol (A : Rule Y H ι) (he : Transitive φ H) (hs : Stable Y H) :
    ∃ P : Tile Y H, P.Dark ∧ P.Central ∧
       ∀ v ∈ A.sol, ∀ i, v i - Y.e (v i) ∈ P.space := by
  classical
  have := A.finite he
  let b := Module.finBasis ℝ A.sol
  let J := Fin (Module.finrank ℝ A.sol)
  let w : J → ι → R := fun j => fun i => (b j).val i - Y.e ((b j).val i)
  have hw (j : J) : w j ∈ A.sol := (Local.subtract hs).preserve (b j).property
  let v : ι × J → R := fun l => w l.2 l.1
  have hv : v ∈ (Rule.pack (fun _ : J => A)).sol := Rule.pack_sol hw
  obtain ⟨P,hP⟩ := Tile.of_rule he hs hv
  have hv' (k : ι × J) : Y.e (v k) = 0 := by
    change Y.e (_ - Y.e _) = 0
    rw [map_sub,Y.idemp,sub_self]
  have hd : P.Dark := by
    intro x hx
    rw [hP] at hx
    obtain ⟨a,ha,rfl⟩ := hx
    simp only [dotProduct,map_sum,Y.pull _ (ha _),hv',mul_zero,sum_const_zero]
  have hm (u : A.sol) (i : ι) : u.val i - Y.e (u.val i) ∈ P.space := by
    let F : A.sol →ₗ[ℝ] R := (LinearMap.id - Y.e).comp ((LinearMap.proj i).comp A.sol.subtype)
    change F u ∈ P.space
    rw [← b.sum_repr u,map_sum]
    apply P.space.sum_mem
    intro j _
    rw [map_smul]
    apply P.space.smul_mem
    rw [hP]
    exact Y.in_block v (i,j)
  refine ⟨P,hd,P.C v hP ?_,fun f hf => hm ⟨f,hf⟩⟩
  rintro L hL hs' ⟨i,j⟩
  have hh := hm ⟨_,hL.preserve (hw j)⟩ i
  change L (v (i,j)) - Y.e (L (v (i,j))) ∈ P.space at hh
  rwa [Local.centered he hL hs' (hv' _),sub_zero] at hh
end Rule

end Katznelson.Lifting.Averaging.ZeroMean
end
