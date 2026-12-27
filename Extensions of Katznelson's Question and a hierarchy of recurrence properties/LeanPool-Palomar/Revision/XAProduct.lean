module
public import Revision.XATimes
public import Revision.XDSymmetric

/-! Products of degree-one coordinates and degree of the universal tensor power. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace


open Substitutions
variable {A E I : Type} [AddCommGroup A] [CommRing E]
theorem product (D : Finset I) (v : I → A → E) (h : ∀ i, Fits 1 (v i)) :
    Fits D.card (fun x => ∏ i ∈ D, v i x) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact constant _ _
  | @insert i D hi ih =>
    simp only [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.add_comm D.card]
    exact (h i).times ih

theorem fits_power (k : ℕ) : Fits k (tensorPower (Fin k)) := by
  have he := product (Finset.univ : Finset (Fin k)) (fun i => (atX i : R → M (Fin k)))
    (fun i => affine (atX i).toLinearMap.toAddMonoidHom)
  rw [Finset.card_univ,Fintype.card_fin] at he
  exact he


end Katznelson.Additive
end
