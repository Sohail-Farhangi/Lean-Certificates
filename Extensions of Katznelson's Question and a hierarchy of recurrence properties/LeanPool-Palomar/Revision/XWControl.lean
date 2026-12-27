module
public import Revision.XWComposition

/-! An open-set simultaneous return criterion for arbitrary systems with polynomial torus orbit charts. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory

open Degree _root_.Katznelson.Lifting.Averaging.Positive

def Controls (V : Set ℤ) := ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
    (q : I → Poly) (a : (I → ℤ) →+ UnitAddTorus J)
    (U : Set (UnitAddTorus J)), (∀ i, (q i).eval 0 = 0) ∧ IsOpen U ∧ 0 ∈ U ∧
      ∀ n, a (values q n) ∈ U → n ∈ V

theorem on_controls {F : List Poly} (h : JointRoot F) {V : Set ℤ} (hv : Controls V) :
    ∃ n, ∀ p ∈ F, p.eval n ∈ V := by
  classical
  obtain ⟨I,J,_,_,q,a,U,hq,hu,hz,hh⟩ := hv
  let P := {p // p ∈ F.toFinset}
  let b : (P × I → ℤ) →+ UnitAddTorus (P × J) :=
    { toFun := fun x j => a (fun i => x (j.1,i)) j.2
      map_zero' := by
        funext j
        change a 0 j.2 = 0
        rw [map_zero]
        rfl
      map_add' := by
        intro x y
        funext j
        exact congrFun (map_add a (fun i => x (j.1,i)) (fun i => y (j.1,i))) j.2 }
  let r (p : P) (x : UnitAddTorus (P × J)) : UnitAddTorus J := fun j => x (p,j)
  have hr (p : P) : Continuous (r p) := continuous_pi fun _ => continuous_apply _
  have hc := compose h (fun i : P × I => i.1.val)
    (fun i => List.mem_toFinset.mp i.1.property) (fun i => q i.2) (fun _ => hq _)
  obtain ⟨n,hn⟩ := torus hc b (isOpen_iInter_of_finite fun p => hu.preimage (hr p))
    (Set.mem_iInter.mpr fun _ => hz)
  refine ⟨n,fun p hp => hh _ ?_⟩
  have ht := Set.mem_iInter.mp hn ⟨p,List.mem_toFinset.mpr hp⟩
  change a (fun i => ((q i).comp p).eval n) ∈ U at ht
  simp only [Polynomial.eval_comp] at ht
  exact ht


end Katznelson.Lifting.Averaging.Phase
end
