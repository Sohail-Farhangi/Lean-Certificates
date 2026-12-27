module
public import Revision.AComplex

/-! §21.2. The realified invariant projection is the complex orthogonal projection. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Plane
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

variable (P : Plane)

theorem fixed_iff (g : P.HC) : g ∈ P.CP.fixed ↔
    ∀ᵐ x ∂P.μ, g (P.S (b 1) x) = g x := by
  rw [P.CP.mem]
  have he : (⇑(P.CP.A 1 g)) =ᵐ[P.μ] (g ∘ P.S (b 1)) :=
    Lp.coeFn_compMeasurePreserving g (P.mp (b 1))
  constructor
  · intro hg
    rw [hg] at he
    exact he.symm
  · intro hg
    exact Lp.ext (he.trans hg)

theorem fixed_complex (g : P.HC) (hg : g ∈ P.CP.fixed) (c : ℂ) : c • g ∈ P.CP.fixed := by
  let U : P.HC →ₗᵢ[ℂ] P.HC := Lp.compMeasurePreservingₗᵢ ℂ _ (P.mp (b 1))
  have hu : U g = g := (P.CP.mem g).mp hg
  exact (P.CP.mem _).mpr ((map_smul U c g).trans (congrArg (c • ·) hu))

theorem projected (f : P.HC) :
    (∀ᵐ x ∂P.μ, P.CP.proj f (P.S (b 1) x) = P.CP.proj f x) ∧
      ∀ g : P.HC, (∀ᵐ x ∂P.μ, g (P.S (b 1) x) = g x) →
        inner ℂ g (f - P.CP.proj f) = 0 := by
  refine ⟨(fixed_iff P _).mp (P.CP.fixed_proj f),?_⟩
  intro g hg
  have gm := (fixed_iff P _).mpr hg
  have h : f - P.CP.proj f ∈ P.CP.fixedᗮ := Submodule.sub_starProjection_mem_orthogonal f
  have u := h g gm
  have v := h (Complex.I • g) (fixed_complex P g gm Complex.I)
  have inner_re (x y : P.HC) : inner ℝ x y = (inner ℂ x y).re := by
    rw [L2.inner_def,L2.inner_def]
    simp_rw [real_inner_eq_re_inner ℂ]
    exact integral_re (L2.integrable_inner (𝕜:=ℂ) x y)
  rw [inner_re] at u
  rw [inner_re, inner_smul_left] at v
  apply Complex.ext
  · exact u
  · simpa using v

end Katznelson.Lifting.Averaging.Plane
end
