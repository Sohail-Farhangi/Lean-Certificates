module
public import Revision.XQTargets

/-! The linear starting case of the induction, including the empty family. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial
variable {F P : Finset Pol} {b : Pol} {d : ℕ}

theorem formula (h : Proper F) (hc : ∀ p ∈ F, p.natDegree ≤ 1)
    (p : Pol) (hp : p ∈ F) : p = C (p.coeff 1) * Polynomial.X := by
  have he := eq_X_add_C_of_natDegree_le_one (hc p hp)
  rwa [coeff_zero_eq_eval_zero,h.1 p hp,map_zero,add_zero] at he

variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X} [Fact (Distal T)]

theorem easy (hm : T.Minimal) (h : Proper F) (hc : ∀ p ∈ F, p.natDegree ≤ 1) :
    Rich T F d := by
  intro V W x hr P hp l
  let u : F → ℤ := fun p => p.val.coeff 1
  have hi : Injective u := by
    intro a b he
    apply Subtype.ext
    exact (formula h hc _ a.property).trans ((congrArg (fun z => C z * Polynomial.X) he).trans
      (formula h hc _ b.property).symm)
  have hn (i : F) : u i ≠ 0 := by
    intro he
    apply h.2 _ i.property
    exact (formula h hc _ i.property).trans (by change C (u i) * _ = _; simp [he])
  obtain ⟨n,h',z,hz,hv,hw⟩ := linear hm hi hn (V:=fun i => V i.val)
    (fun i => hr.opens _ i.property) hr.base hr.zone hr.ambient hr.init hr.seed
    (fun i => hr.common _ i.property) P hp l
  refine ⟨_,h',z,hz,?_,hw⟩
  intro p he
  have he' : p.eval n = p.coeff 1 * n :=
    (congrArg (Polynomial.eval n) (formula h hc p he)).trans (by rw [eval_mul,eval_C,eval_X])
  rw [he']
  exact hv ⟨p,he⟩


end Katznelson.Progression
end
