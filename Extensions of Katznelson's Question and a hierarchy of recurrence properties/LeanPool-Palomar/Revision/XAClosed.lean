module
public import Revision.XAOps

/-! The space of bounded-degree polynomials is closed for pointwise convergence. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {p q : A → B} {d : ℕ}

variable [TopologicalSpace B] [IsTopologicalAddGroup B] [T2Space B]
omit [AddCommGroup B] [IsTopologicalAddGroup B] [T2Space B] in
theorem shift_cont (a : A) : Continuous (shift a : (A → B) → A → B) :=
  continuous_pi fun _ => continuous_apply _

omit [T2Space B] in
theorem inc_cont (a : A) : Continuous (inc a : (A → B) → A → B) :=
  (shift_cont a).sub continuous_id

theorem fits_closed (d : ℕ) : IsClosed {p : A → B | Fits d p} := by
  induction d with
  | zero =>
    simp only [Fits,Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (inc_cont i) continuous_const
  | succ d ih =>
    simp only [Fits,Set.ofPred_forall]
    exact isClosed_iInter fun i => ih.preimage (inc_cont i)


end Katznelson.Additive
end
