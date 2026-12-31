module

public import PMix.SectorCrossing
public import PMix.SectorArray

/-! # A single range intersection of two equal-sized arrays -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {X Γ : Type*} {g : Γ → X → X} {K : Subfield ℝ} {r : K}
    {n : ℕ} [NeZero n] {H V : Axis K g}

theorem Corners.moved {p : Corner r → Fin n → X} (h : Corners H V r p) (hm : Moves g)
    (x : Corner r) {f e : Equiv.Perm X} (hf : Acts g f) (he : Acts g e)
    (i j k : Fin n) (hk : k ≠ i) (hc : e (f (p x i)) = f (p x j))
    (ho : ∀ a, a ≠ i → ∀ b, e (f (p x a)) ≠ f (p x b)) :
    Crossing g n (f (p x j)) := by
  let U := f '' range (p x)
  have hu := hf.patch hm (h.patch hm x)
  have mem (a : Fin n) : f (p x a) ∈ U := mem_image_of_mem _ (mem_range_self _)
  refine ⟨⟨U,e '' U,e (f (p x k)),hu,he.patch hm hu,mem j,
    ⟨_,mem i,hc⟩,?_,mem_image_of_mem _ (mem k),?_⟩⟩
  · rintro _ ⟨_,⟨b,rfl⟩,rfl⟩ ⟨_,⟨_,⟨a,rfl⟩,rfl⟩,ha⟩
    have h' : a = i := by_contra (fun hn ↦ ho a hn b ha)
    subst a
    exact ha.symm.trans hc
  rintro ⟨_,⟨b,rfl⟩,hb⟩
  exact ho k hk b hb.symm

end PMix.Sectors
