module
public import Katznelson.CutCore

/-! Discrete color observations yield a lens for the two closed tests and a clopen witness. -/
@[expose] public section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

def idx (a : Aux) : ℕ := (Fintype.equivFin Aux a).val
theorem idx_inj : Function.Injective idx :=
  Fin.val_injective.comp (Fintype.equivFin Aux).injective

variable {X : Type} [TopologicalSpace X]

theorem closed_pair (f : X → Paint) (hc : Continuous f) (q : Paint → Paint → Prop) :
    IsClosed {w : X × X | q (f w.1) (f w.2)} :=
  (isClosed_discrete {w : Paint × Paint | q w.1 w.2}).preimage
    ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))

def lens (f : X → Paint) (hc : Continuous f) : Lens X where
  J x := idx (f x).1
  Z x := (f x).2
  closed a := closed_pair f hc (fun x y => idx x.1 = idx y.1 ∧ y.2 - x.2 = Reading.unit a)
  loose a := closed_pair f hc (fun x y => idx x.1 = idx y.1 → y.2 - x.2 = Reading.unit a)

theorem cylinder [Nonempty X] (T : System X) {R : Set ℕ}
    {f : X → Paint} (hc : Continuous f)
    (sep : ∀ d ∈ R, ∀ x, f (T d x) ≠ f x) :
    ∃ U : Set X, IsClopen U ∧ U.Nonempty ∧ ¬ T.Returns R U := by
  obtain ⟨x⟩ := ‹Nonempty X›
  refine ⟨f ⁻¹' {f x},⟨(isClosed_discrete _).preimage hc,
    (isOpen_discrete _).preimage hc⟩,⟨x,rfl⟩,?_⟩
  rintro ⟨n,hn,_,y,hy,hz⟩
  exact sep n hn y ((show f (T n y) = f x from hz).trans (Eq.symm hy))

end Katznelson.Limit
end
