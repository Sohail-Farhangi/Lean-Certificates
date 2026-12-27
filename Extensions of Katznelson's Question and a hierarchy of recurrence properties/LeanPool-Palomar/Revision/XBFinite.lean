module
public import Revision.XATimes

/-! Closure rules for maps of unspecified finite difference degree. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace



variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def FiniteDegree (p : A → B) := ∃ d, Fits d p

theorem FiniteDegree.map {p : A → B} (hp : FiniteDegree p) (L : B →+ C) :
    FiniteDegree (L ∘ p) := hp.imp fun _ h => h.map L

theorem FiniteDegree.add {p q : A → B} (hp : FiniteDegree p) (hq : FiniteDegree q) :
    FiniteDegree (fun x => p x + q x) := by
  obtain ⟨d,h⟩ := hp
  obtain ⟨e,k⟩ := hq
  exact ⟨max d e,(h.raise (le_max_left ..)).add (k.raise (le_max_right ..))⟩

variable {E : Type} [CommRing E]
theorem FiniteDegree.mul {p q : A → E} (hp : FiniteDegree p) (hq : FiniteDegree q) :
    FiniteDegree (fun x => p x * q x) := by
  obtain ⟨d,h⟩ := hp
  obtain ⟨e,k⟩ := hq
  exact ⟨_,h.times k⟩

theorem FiniteDegree.prod {I : Type} (D : Finset I) (v : I → A → E)
    (h : ∀ i, FiniteDegree (v i)) : FiniteDegree (fun x => ∏ i ∈ D, v i x) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact ⟨0,constant _ _⟩
  | @insert i D hi ih =>
    simp only [prod_insert hi]
    exact (h i).mul ih


end Katznelson.Additive
end
