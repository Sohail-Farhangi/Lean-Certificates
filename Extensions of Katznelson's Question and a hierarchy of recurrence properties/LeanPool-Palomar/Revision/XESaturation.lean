module
public import Revision.XEPivot
public import Revision.XEContext

/-! Full saturation of every finite linear progression space over the factor of all continuation contexts. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive

variable {X I : Type} [MetricSpace X] {T : System X}
variable {u : I → ℤ} [Fintype I]

theorem saturated (hu : Injective u) {x y : I → X} (h : x ∈ space T u)
    (hy : ∀ i, Agree T Set.univ (x i) (y i)) : y ∈ space T u := by
  classical
  let w (D : Finset I) := fun i => if i ∈ D then y i else x i
  have hw (D : Finset I) : w D ∈ space T u := by
    induction D using Finset.induction_on with
    | empty => simpa [w] using h
    | @insert i D hi ih =>
      apply putAt u i
      have hr := readAt u ih i
      have hc : ∀ j, shiftAt u i j ≠ 0 :=
        fun j => sub_ne_zero.mpr (hu.ne j.property)
      have he : omitAt i (w (insert i D)) = omitAt i (w D) := by
        funext j
        simp [omitAt,w,j.property]
      rw [he,show w (insert i D) i = y i by simp [w],← hy i _ (shiftAt u i) trivial hc]
      rwa [show x i = w D i by simp [w,hi]]
  simpa [w] using hw Finset.univ

theorem aps (hu : Injective u) {V : I → Set X} (hv : ∀ i, IsOpen (V i))
    {x : X} (hx : ∀ i, ∃ y ∈ V i, Agree T Set.univ x y) :
    ∃ n : ℤ, ∃ z : X, ∀ i, T (u i*n) z ∈ V i := by
  choose y hy hr using hx
  have h : (fun _ => x) ∈ space T u :=
    subset_closure ⟨(0,x),funext fun i => by simp [T.zero]⟩
  have h' := saturated hu h hr
  obtain ⟨_,hm,⟨n,z⟩,rfl⟩ := mem_closure_iff.mp h' (⋂ i : I, (fun w : I → X => w i) ⁻¹' V i)
    (isOpen_iInter_of_finite fun i : I => (hv i).preimage (show Continuous (fun w : I → X => w i) from continuous_apply i)) (Set.mem_iInter.mpr hy)
  exact ⟨n,z,Set.mem_iInter.mp hm⟩


end Katznelson.Progression
end
