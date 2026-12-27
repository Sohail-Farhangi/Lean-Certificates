module
public import Revision.XKSynchronize

/-! A late simultaneous rigid time for every finite list of linear forms at any fixed point of a distal space. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X} [Fact (Distal T)]

variable {I : Type} (u : I → ℤ)

def gear (T : System X) (n : ℤ) (i : I) := step T (u i*n)

theorem back_gear (T : System X) [Fact (Distal T)] (l : ℤ) :
    (1 : I → E T) ∈ closure (gear u T '' Set.Ici l) := by
  let S := gear u T '' Set.Ici (max 0 l)
  have hj (p q) (hp : p ∈ S) (hq : q ∈ S) : p*q ∈ S := by
    obtain ⟨a,ha,rfl⟩ := hp
    obtain ⟨b,hb,rfl⟩ := hq
    refine ⟨a+b,?_,?_⟩
    · simp only [Set.mem_Ici] at ha hb ⊢; omega
    funext i
    simp only [Pi.mul_apply, gear,mul_add,step_add]
  have hr (p q) (hp : p ∈ S) (hq : q ∈ closure S) : p*q ∈ closure S := by
    obtain ⟨a,ha,rfl⟩ := hp
    have hc : Continuous (fun z : I → E T => gear u T a * z) :=
      continuous_pi fun i => (Hull.left T _).comp (continuous_apply i)
    exact closure_minimal (t := (fun z => gear u T a * z) ⁻¹' closure S)
      (fun _ hz => subset_closure (hj _ _ ⟨a,ha,rfl⟩ hz)) (isClosed_closure.preimage hc) hq
  have hh (p) (hp : p ∈ closure S) (q) (hq : q ∈ closure S) : p*q ∈ closure S :=
    closure_minimal (t := (fun z => z*q) ⁻¹' closure S)
      (fun _ hz => hr _ q hz hq) (isClosed_closure.preimage (Right.shift q)) hp
  obtain ⟨e,he,hi⟩ := exists_idempotent_in_compact_subsemigroup Right.shift (closure S)
    (Set.nonempty_Ici.image _).closure isClosed_closure.isCompact hh
  have hu : e = 1 := mul_left_cancel (a:=e) (by rwa [mul_one])
  exact closure_mono (Set.image_mono (Set.Ici_subset_Ici.mpr (le_max_right 0 l))) (hu ▸ he)


end Katznelson.Progression
end
