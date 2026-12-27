module
public import Revision.RRealize
public import Revision.RCompose
public import Revision.RRich

/-! Measurable irreducible reduction for any compact matrix group, without assuming ergodicity of the group extension. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace Reduction
open TopologicalSpace
variable {Z : Process} {K : Type} [Group K] [MetricSpace K] [CompactSpace K]
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]


namespace Raw
variable (p : Raw Z K) (D : Set Z.Y) (u : K)
open scoped Classical

variable {E : Type} [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] (ρ : Curves.Model K E)

include ρ in
theorem matrix_reduction (h : Z.Ergodic) :
    ∃ H : Subgroup K, IsClosed (H : Set K) ∧ ∃ b : Z.Y → K, Measurable b ∧
      ∃ α : RegisterAction.Cocycle Z H, ∀ j, ∀ᵐ z ∂Z.μ,
        (α.C j z : K) = p.twisted b j z := by
  obtain ⟨H,hc,hp,hm⟩ := minimal ρ p.fits p.full
  let _ : CompactSpace H := isCompact_iff_compactSpace.mp hc.isCompact
  obtain ⟨b,hb,q,he⟩ := p.realize hc hp
  have ht : q.irreducible := by
    intro J hj hr
    have hd : IsClosed ((J.map H.subtype) : Set K) :=
      (hj.isCompact.image (continuous_subtype_val (p:=fun k : K => k ∈ H))).isClosed
    have hl : J.map H.subtype ≤ H := by
      rintro _ ⟨y,_,rfl⟩
      exact y.property
    have hs := hm _ hd (p.composed b hb q he hr) hl
    intro x _
    obtain ⟨y,hy,hxy⟩ := hs x.property
    exact (Subtype.ext hxy : y = x) ▸ hy
  exact ⟨H,hc,b,hb,q.rich h ht,he⟩

end Raw
end Reduction

end Katznelson.Lifting
end
