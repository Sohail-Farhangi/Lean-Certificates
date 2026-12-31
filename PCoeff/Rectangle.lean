module

public import PCoeff.Atom

/-! # Representing cylinders, including cylinders with unused coordinates -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Rare

open Pressure
variable {ι X : Type*} (W : Window ι X) {j n i : ℕ}


variable {a b l : ℤ} {U : Set X} {m : ℕ}

theorem realize (h : Cylinder W.letters a b U) (hl : l ≤ a) (hr : b < l + m) :
    ∃ E : Set (Word ι m), U = block W m l ⁻¹' E := by
  refine ⟨block W m l '' U,Set.Subset.antisymm (Set.subset_preimage_image _ _) ?_⟩
  rintro y ⟨x,hx,he⟩
  apply h x y _ hx
  intro k hk hk'
  have h' := congrFun he ⟨(k-l).toNat,by omega⟩
  dsimp [block] at h'
  rwa [show l+((k-l).toNat:ℤ) = k by omega] at h'

theorem right_size (l b : ℤ) : b < l + ((b-l+1).toNat:ℤ) := by omega

theorem rectangle (E : Set (Word ι m)) (F : Set (Word ι n)) (l : ℤ) :
    ∃ J : Set (Word ι (m+n)),
      (block W m l ⁻¹' E ∩ block W n (l+m) ⁻¹' F) = block W (m+n) l ⁻¹' J ∧
      ∀ u v, Fin.append u v ∈ J ↔ u ∈ E ∧ v ∈ F := by
  let f := Fin.appendEquiv (α := ι) m n
  refine ⟨f.symm ⁻¹' (E ×ˢ F),?_,?_⟩
  · ext x
    change _ ↔ f.symm (block W (m+n) l x) ∈ E ×ˢ F
    rw [← append_block]
    change _ ↔ f.symm (f (block W m l x, block W n (l+m) x)) ∈ _
    rw [f.symm_apply_apply]
    rfl
  intro u v
  change f.symm (f (u,v)) ∈ E ×ˢ F ↔ _
  rw [f.symm_apply_apply]
  rfl

end Rare
end PMix.Fixed
