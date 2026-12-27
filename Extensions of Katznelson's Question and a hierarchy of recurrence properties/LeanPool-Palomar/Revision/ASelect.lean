module
public import Revision.AOrbit
public import Revision.AWeights

/-! Lemma 21.2 for one orthogonal representation whose uniform returns force invariance. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Powers
variable (U : Powers E)
variable [CompleteSpace E] {V : Times}
theorem projected (h : Windows V) (hr : U.Detects V) (x : E) (r : ℕ) :
    U.proj x ∈ U.hull x (V r) := by
  have hh (i : ℕ) : ∃ y ∈ U.hull x (V i), ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    obtain ⟨j,hj⟩ := h.inhabited i
    exact ⟨_,U.inside x hj,by rw [LinearIsometry.norm_map]⟩
  obtain ⟨y,hy,ht⟩ := center (fun i => U.hull x (V i)) (fun _ => isClosed_closure)
    (fun _ => (convex_convexHull _ _).closure) ((U.monotone x).comp_antitone h.anti)
    (fun i => let ⟨y,hy,_⟩ := hh i; ⟨y,hy⟩) _ hh
  have he := hr y (fun n hn => ht _ (fun i => U.absorb h x i (hn (i+1)) (hy _))
    (fun _ => LinearIsometry.norm_map _ _))
  have hp : U.proj x = y := by
    refine U.fixed.eq_starProjection_of_mem_of_inner_eq_zero he (fun w hw => ?_)
    rw [inner_sub_left,U.pair (hy 0) hw,sub_self]
  exact hp.symm ▸ hy r

theorem approximate (h : Windows V) (hr : U.Detects V) (x : E) (r : ℕ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ α : Weight, α.On (V r) ∧ dist (α.avg (fun i => U.A i x)) (U.proj x) < ε :=
  Weight.near (U.projected h hr x r) he
end Powers

end Katznelson.Lifting.Averaging
end
