module
public import Revision.XAConstant

/-! The image closure of a polynomial on a divisible group is a coset, with no character-separation hypothesis. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace


variable {A B : Type} [AddCommGroup A] [AddCommGroup B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] [T2Space B] {u v : Transform A B} {d : ℕ} {p : A → B}

variable [CompactSpace B]
omit [T2Space B] in
theorem strip_const (hd : Divided A) (hp : Fits d p) (x : A) :
    strip (closure (Set.range p)) (p x) = strip (closure (Set.range p)) (p 0) := by
  let S := closure (Set.range p)
  have : IsClosed (periods S : Set B) := periods_closed isClosed_closure
  have hc : Continuous (strip S) := QuotientAddGroup.continuous_mk
  refine constant_reduced hd (hp.map (strip S)) ?_ x
  intro z hz
  have he : closure (Set.range (strip S ∘ p)) = strip S '' S := by
    rw [Set.range_comp,hc.isClosedMap.closure_image_eq_of_continuous hc]
  rw [he] at hz
  exact strip_zero S hz

omit [T2Space B] in
theorem polynomial_return (hd : Divided A) (hp : Fits d p)
    (h : ∀ {D : Type} [AddCommGroup D] (L : B →+ D), (∀ x, L (p x) = L (p 0)) →
      L (p 0) = 0) : 0 ∈ closure (Set.range p) := by
  let S := closure (Set.range p)
  have he := h (strip S) (strip_const hd hp)
  exact saturated ⟨p 0,subset_closure ⟨0,rfl⟩,he.trans (map_zero _).symm⟩


end Katznelson.Additive
end
