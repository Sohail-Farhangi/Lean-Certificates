module
public import Revision.XBLinear
public import Revision.XBEvaluate
public import Revision.XBTest

/-! Joint compact returns of polynomial phases under a common rational substitution. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Substitutions

variable {B : Type} [AddCommGroup B] {p : R → B} {d : ℕ}

variable {I : Type} [Fintype I] {g : R}

theorem finite_tests (g : R) (v : I → R) (d : ℕ) :
    FiniteDegree (tests v d ∘ param g) := by
  refine finite_pi fun i => finite_pi fun k => ?_
  apply FiniteDegree.prod (Finset.univ : Finset (Fin (k.val+1)))
    (fun j x => atX j ((v i).comp (param g x)))
  intro j
  exact (finite_comp (finite_param g) (v i)).map (atX j).toLinearMap.toAddMonoidHom

variable [TopologicalSpace B] [IsTopologicalAddGroup B] [CompactSpace B]

theorem joint_return (hp : Fits d p) (h0 : p 0 = 0) (hg : 0 < g.natDegree)
    (hs : IsCoprime g (Polynomial.derivative g)) (v : I → R) (hv : ∀ i, g ∣ v i) :
    0 ∈ closure (Set.range fun b : R => fun i => p ((v i).comp (param g b))) := by
  obtain ⟨L,hL⟩ := linearize hp h0
  obtain ⟨u,hu⟩ := all_kill hg hs v hv d
  let T : (I → Stack d) →+ (I → B) :=
    { toFun := fun x i => L (x i)
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have he : T ∘ tests v d ∘ param g =
      fun b i => p ((v i).comp (param g b)) := by
    funext b i
    exact hL _
  rw [← he]
  exact force_return _ T (finite_tests g v d) u hu


end Katznelson.Additive
end
