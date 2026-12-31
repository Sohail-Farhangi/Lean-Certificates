module

public import PMix.SectorMotion

/-! # Extending a finite reversible motion by the identity -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Triad
open PMix.Sectors
open scoped Classical
variable {X Γ : Type*} {g : Γ → X → X} {U V W : Set X} {a b c x y z : X}
  {e f : Equiv.Perm X} {n : ℕ}


theorem perm_of_finite {m : X → X} (hU : U.Finite) (hi : MapsTo m U U)
    (hj : InjOn m U) (hf : ∀ x, x ∉ U → m x = x)
    (hp : ∀ x y, PairLink g x y (m x) (m y) ∧ PairLink g (m x) (m y) x y) :
    ∃ e : Equiv.Perm X, Acts g e ∧ ∀ x, e x = m x := by
  have hm : Function.Bijective m := by
    constructor
    · intro x y he
      by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
      · exact hj hx hy he
      · exact False.elim (hy ((he.trans (hf _ hy)) ▸ hi hx))
      · exact False.elim (hx ((he.symm.trans (hf _ hx)) ▸ hi hy))
      simpa only [hf x hx,hf y hy] using he
    intro y
    by_cases hy : y ∈ U
    · have := hU.to_subtype
      let r : U → U := fun x ↦ ⟨m x,hi x.property⟩
      have hr : Function.Injective r :=
        fun a b h ↦ Subtype.ext (hj a.property b.property (congrArg Subtype.val h))
      obtain ⟨x,hx⟩ := Finite.surjective_of_injective hr ⟨y,hy⟩
      exact ⟨x,congrArg Subtype.val hx⟩
    exact ⟨y,hf y hy⟩
  let e := Equiv.ofBijective m hm
  refine ⟨e,⟨fun a b ↦ (hp a b).1,?_⟩,fun _ ↦ rfl⟩
  intro a b
  have hb : PairLink g (e (e.symm a)) (e (e.symm b)) (e.symm a) (e.symm b) :=
    (hp _ _).2
  simpa using hb

end Triad

end PMix.Fixed
