module
public import Revision.ULWindow

/-! Closedness and the determining window for coset representatives. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness


namespace RegisterAction
open scoped Pointwise
namespace Stability
variable {A : Register} {K : Type} [Group K] [TopologicalSpace K]
    (P : Pack A K)

variable [IsTopologicalGroup K] [T2Space K]

omit [T2Space K] in
theorem closed_L : IsClosed (L P : Set (Array A K)) := by
  have hc : IsClosed {x | Conjugates P x} := by
    unfold Conjugates
    refine isClosed_setOf_forall' fun y => isClosed_setOf_forall' fun _ => ?_
    exact P.closed.preimage (show Continuous (fun x => x*y*x⁻¹) from
      (continuous_id.mul continuous_const).mul continuous_inv)
  have hh : IsClosed {x | Coherent P x} := by
    unfold Coherent
    refine isClosed_setOf_forall' fun a => ?_
    exact P.closed.preimage ((shift_cont A a).mul continuous_inv)
  exact hc.inter ((hc.preimage continuous_inv).inter hh)

omit [T2Space K] [IsTopologicalGroup K] in
theorem from_window {F : Set A.Row} (hf : Determines P F)
    {x : Array A K} (hx : x ∈ L P) (h : Projected F x P.H) : x ∈ P.H := by
  obtain ⟨y,hy,he⟩ := h
  apply hf
  intro a
  refine ⟨_,P.H.mul_mem (hx.2.2 a) hy,fun i hi => ?_⟩
  simp [he i hi]

omit [T2Space K] [IsTopologicalGroup K] in
theorem agree {F : Set A.Row} (hf : Determines P F)
    {x y : Array A K} (hx : x ∈ L P) (hy : y ∈ L P)
    (h : ∀ i ∈ F, x i = y i) : x*y⁻¹ ∈ P.H :=
  from_window P hf ((L P).mul_mem hx ((L P).inv_mem hy))
    ⟨1,P.H.one_mem,fun i hi => by simp [h i hi]⟩

omit [T2Space K] [IsTopologicalGroup K] in
theorem moved {x : Array A K} (hx : x ∈ L P)
    {f : Congruences.Auto A} (hf : Carries P P f) :
    x ∘ f ∈ L P := by
  have hc {y : Array A K} (hy : Conjugates P y) : Conjugates P (y ∘ f) := by
    intro a ha
    have he := (hf _).mp (hy _ ((carry_inv P P hf a).mp ha))
    have he' : (y*(a ∘ f.symm)*y⁻¹) ∘ f = (y ∘ f)*a*(y ∘ f)⁻¹ := by ext1; simp
    rwa [he'] at he
  refine ⟨hc hx.1,hc hx.2.1,?_⟩
  intro a
  have he := (hf _).mp (hx.2.2 (f a))
  have he' : (shift A (f a) x * x⁻¹) ∘ f = shift A a (x ∘ f) * (x ∘ f)⁻¹ := by
    ext1; simp [shift]
  rwa [he'] at he


end Stability

end RegisterAction

end Katznelson.Lifting
end
