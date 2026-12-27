module
public import Revision.ZCore

/-! Scalar-valued mutual dot products imply finite dimension, without any hypothesis of finite dimension on the function algebra. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Matrix
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R}
namespace State
variable {ι : Type} [Fintype ι] (S : Submodule ℝ (ι → R))

theorem bounded_rank (h : ∀ x y : S, x.val ⬝ᵥ y.val =
    algebraMap ℝ R (φ.m (x.val ⬝ᵥ y.val))) (T : Submodule ℝ S) [FiniteDimensional ℝ T] :
    Module.finrank ℝ T ≤ Fintype.card ι := by
  let : InnerProductSpace.Core ℝ S := φ.form S
  let : NormedAddCommGroup S := InnerProductSpace.Core.toNormedAddCommGroup (𝕜:=ℝ)
  let : InnerProductSpace ℝ S := InnerProductSpace.ofCore (φ.form S).toCore
  let b := stdOrthonormalBasis ℝ T
  let A := Matrix.of fun i => (b i).val.val
  have he : A * Aᵀ = 1 := by
    ext i j
    change (b i).val.val ⬝ᵥ (b j).val.val = _
    rw [h]
    change algebraMap ℝ R ⟪b i,b j⟫ = _
    rw [b.inner_eq_ite,Matrix.one_apply]
    split <;> simp
  simpa using φ.card A he

theorem finite (h : ∀ x y : S, x.val ⬝ᵥ y.val =
    algebraMap ℝ R (φ.m (x.val ⬝ᵥ y.val))) : FiniteDimensional ℝ S := by
  classical
  let b := Module.Free.chooseBasis ℝ S
  rcases finite_or_infinite (Module.Free.ChooseBasisIndex ℝ S) with hf|hi
  · exact Module.Finite.of_basis b
  let j : Fin (Fintype.card ι+1) → Module.Free.ChooseBasisIndex ℝ S :=
    fun i => Infinite.natEmbedding _ i.val
  have hj : Injective j := (Infinite.natEmbedding _).injective.comp Fin.val_injective
  have hl := b.linearIndependent.comp j hj
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range (b ∘ j))) :=
    Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  have hk := bounded_rank S h (Submodule.span ℝ (Set.range (b ∘ j)))
  rw [finrank_span_eq_card hl,Fintype.card_fin] at hk
  omega

end State

end Katznelson.Lifting.Averaging.ZeroMean
end
