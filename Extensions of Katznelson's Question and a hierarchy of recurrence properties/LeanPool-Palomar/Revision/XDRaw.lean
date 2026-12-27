module
public import Revision.XDOrder

/-! Expand mixed derivatives against a kernel of independent directions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I E : Type} {f g : R} {w : I → ℕ} {q : E → I → R}

abbrev Assign (I : Type) := (I → I) × (I → Bool)

def put (a : Assign I) (i : I) : Arg I := (a.1 i,a.2 i)

def assignEquiv (I : Type) : Assign I ≃ (I → Arg I) where
  toFun := put
  invFun u := (fun i => (u i).1,fun i => (u i).2)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype I]
def attached (f : R) (p : Form I) (a : Assign I) : M I :=
  eval (point I f) ((∏ i, diffOp (M I) (put a i)).val p)

open scoped Classical in
def raw (f : R) (p : Form I) (K : M I) : M I :=
  ∑ a : Assign I, rename a.1 (parts a.2 K) * attached f p a

theorem raw_pure (f : R) (p : Form I) (v : I → R) :
    raw f p (purePoly v) = eval (point I f) ((∏ i, directOp (point I (v i))).val p) := by
  classical
  rw [expand_dir]
  apply Fintype.sum_equiv (assignEquiv I)
  intro a
  have he : rename a.1 (parts a.2 (purePoly v)) =
      ∏ i, point I (v i) (assignEquiv I a i) := by
    rw [parts_pure,purePoly,map_prod]
    refine Finset.prod_congr rfl ?_
    intro i _
    rw [on_atX,rename_X]
    rfl
  rw [he]
  rfl


end Katznelson.Substitutions
end
