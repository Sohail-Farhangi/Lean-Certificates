module
public import Revision.XRFinite

/-! Sums and tensor products of tuples show that finite-module members form a real algebra. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Fibres
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
open Averaging.ZeroMean Averaging.ZeroMean.Realized
variable {Y Z : Process} (q : Levels.Factor Y Z)

variable {q} {x y : B Y.μ}

theorem Member.add (hx : Member q x) (hy : Member q y) : Member q (x+y) := by
  obtain ⟨ι,_,u,hu,a,rfl⟩ := hx
  obtain ⟨κ,_,v,hv,b,rfl⟩ := hy
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim u v,?_,Sum.elim a b,?_⟩
  · intro n i
    cases i with
    | inl i =>
      obtain ⟨c,hc⟩ := hu n i
      exact ⟨Sum.elim c (fun _ => 0),by simp [Fintype.sum_sum_type,hc]⟩
    | inr i =>
      obtain ⟨c,hc⟩ := hv n i
      exact ⟨Sum.elim (fun _ => 0) c,by simp [Fintype.sum_sum_type,hc]⟩
  simp [Fintype.sum_sum_type]

theorem Member.mul (hx : Member q x) (hy : Member q y) : Member q (x*y) := by
  obtain ⟨ι,_,u,hu,a,rfl⟩ := hx
  obtain ⟨κ,_,v,hv,b,rfl⟩ := hy
  have hm (c : ι → B Z.μ) (d : κ → B Z.μ) :
      (∑ i, B.pull q.mp (c i)*u i) * (∑ j, B.pull q.mp (d j)*v j) =
      ∑ k : ι × κ, B.pull q.mp (c k.1*d k.2)*(u k.1*v k.2) := by
    rw [Finset.sum_mul,Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => by rw [map_mul]; ring
  refine ⟨ι × κ,inferInstance,fun k => u k.1 * v k.2,?_,fun k => a k.1*b k.2,hm a b⟩
  intro n k
  obtain ⟨c,hc⟩ := hu n k.1
  obtain ⟨d,hd⟩ := hv n k.2
  exact ⟨fun l => c l.1*d l.2,by rw [map_mul,hc,hd]; exact hm c d⟩

def members (q : Levels.Factor Y Z) : Subalgebra ℝ (B Y.μ) where
  carrier := {x | Member q x}
  zero_mem' := by simpa using base_member q 0
  one_mem' := by simpa using base_member q 1
  add_mem' := Member.add
  mul_mem' := Member.mul
  algebraMap_mem' c := by simpa using base_member q (algebraMap ℝ _ c)


end Katznelson.Lifting.Fibres
end
