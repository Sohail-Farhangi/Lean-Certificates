module
public import Revision.ZPreserve
public import Revision.ZDual

/-! The maximal algebra is already closed under bounded orthogonal testing and carries an equivariant conditional expectation. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
variable {R : Type} [CommRing R] [Algebra ℝ R] {φ : State R} {Y : Base φ} {H : Acts R}
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {H' : Acts R} {g : Sym R}
theorem basis_maximal (hb : HasBases φ) (hi : ∀ a ∈ H, a⁻¹ ∈ H)
    (hp : ∀ a ∈ H, ∀ x, φ.m (a x) = φ.m x)
    {T : Set R} (ht : ∀ z ∈ T, φ.m z = 0) :
    ∃ Y : Base φ, Maximal (Admits φ H T) Y.S ∧ ∀ a ∈ H, Respect Y a := by
  obtain ⟨A,hA,hm⟩ := max_alg H ht
  obtain ⟨Y,hy⟩ := hb A
  have hh : Admits φ H T Y.S := by
    refine ⟨fun x hx z hz => hy.2 x hx z fun a ha => hA.1 a ha z hz,
      fun a ha => hy.invar (hp _ ha) (hA.2 _ ha)⟩
  have he := le_antisymm (hm hh hy.1) hy.1
  refine ⟨Y,by rw [he]; exact ⟨hA,hm⟩,fun a ha => ?_⟩
  exact Y.respect (hp a ha) (hh.2 a ha) (hh.2 _ (hi a ha))

end Katznelson.Lifting.Averaging.ZeroMean
end
