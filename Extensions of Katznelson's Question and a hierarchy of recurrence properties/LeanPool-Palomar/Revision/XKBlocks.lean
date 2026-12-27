module
public import Revision.XKStream

/-! The closed constraint satisfied by all scalar dilations of a centered polynomial orbit. -/
@[expose] public section
noncomputable section
namespace Katznelson.RightGroup
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Progression
variable {G : Type} [Group G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [Right G]
    (S : Tower G) (r m : ℕ)

def Block (S : Tower G) (r m : ℕ) (f : ℤ → G) : Prop :=
  f 0 = 1 ∧ ∀ a : Fin m → ℤ, (fun A => f (gap a A)) ∈ cube S r ∅

theorem block_close : IsClosed {f : ℤ → G | Block S r m f} := by
  unfold Block
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine IsClosed.inter (isClosed_eq (continuous_apply _) continuous_const)
    (isClosed_iInter fun a => ?_)
  exact (cube_closed S r ∅).preimage
    (show Continuous (fun f : ℤ → G => fun A => f (gap a A)) from
      continuous_pi fun _ => continuous_apply _)

omit [CompactSpace G] [T2Space G] [Right G] in
theorem encode {p : Polynomial ℤ} (hp : Fits r p) (hp0 : p.eval 0 = 0) (x : G) (n : ℤ) :
    Block S r m (fun k => x ^ p.eval (k*n)) := by
  refine ⟨by simp [hp0],fun a => ?_⟩
  have h : Shape 1 (fun A => gap a A*n) := by
    exact (omitted a Finset.univ).mul (Shape.constant 0 n)
  exact embed_shape S r x (hp _ _ h)


end Katznelson.RightGroup
end
