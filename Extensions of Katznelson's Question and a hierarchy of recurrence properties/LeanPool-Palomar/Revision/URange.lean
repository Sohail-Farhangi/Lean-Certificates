module
public import Revision.UMap

/-! Taking products and inverses of entire limit sets. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


open scoped Pointwise
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K] (p : Ultra) (A B : ℤ → Set K)

theorem reach_mul :
    reach p (fun t => A t * B t) = reach p A * reach p B := by
  let f : K × K → K := fun x => x.1*x.2
  have hh (X Y : Set K) : X*Y = f '' (X ×ˢ Y) := by
    ext z
    constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
    rintro ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
    exact ⟨x,hx,y,hy,rfl⟩
  simp only [hh,reach_map (f:=f) continuous_mul,reach_prod]

theorem reach_inv :
    reach p (fun t => (A t)⁻¹) = (reach p A)⁻¹ := by
  have hv (X : Set K) : X⁻¹ = (fun x => x⁻¹) '' X := by ext; simp
  simp only [hv,reach_map (f:=fun x : K => x⁻¹) continuous_inv]

end Katznelson.Lifting
end
