module
public import Revision.URange
public import Revision.UConfig

/-! The semigroup of row changes acts on closed configuration sets, preserving products and inverses. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
variable (A : Register) {K : Type} [TopologicalSpace K]
  [CompactSpace K] [T2Space K]

theorem turn_add {p q : Ultra} (hp : baseF p ≤ around) (hq : baseF q ≤ around)
    (E : Set (Array A K)) :
    turn A (p+q) E = turn A p (turn A q E) := by
  unfold turn
  rw [reach_sum]
  apply reach_congr
  filter_upwards [A.compose.filter_mono hp] with t ht
  rw [← reach_map (twist_cont A t)]
  apply reach_congr
  filter_upwards [ht.filter_mono hq] with s hs
  have he : twist A (K:=K) (t+s) = twist A t ∘ twist A s :=
    funext fun x => funext fun r => congrArg x (hs r)
  rw [he,Set.image_comp]

variable [Group K] [IsTopologicalGroup K]

theorem turn_mul (p : Ultra) (E F : Set (Array A K)) :
    turn A p (E*F) = turn A p E * turn A p F := by
  unfold turn
  rw [← reach_mul]
  apply reach_congr
  apply Eventually.of_forall
  intro t
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,z,hz,rfl⟩,rfl⟩
    exact ⟨_,⟨y,hy,rfl⟩,_,⟨z,hz,rfl⟩,rfl⟩
  rintro ⟨_,⟨y,hy,rfl⟩,_,⟨z,hz,rfl⟩,rfl⟩
  exact ⟨y*z,⟨y,hy,z,hz,rfl⟩,rfl⟩

theorem turn_inv (p : Ultra) (E : Set (Array A K)) :
    turn A p E⁻¹ = (turn A p E)⁻¹ := by
  unfold turn
  rw [← reach_inv]
  apply reach_congr
  apply Eventually.of_forall
  intro t
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨y⁻¹,hy,rfl⟩
  rintro ⟨y,hy,he⟩
  exact ⟨y⁻¹,by simpa,show (twist A t y)⁻¹ = _ by rw [he,inv_inv]⟩

end RegisterAction

end Katznelson.Lifting
end
