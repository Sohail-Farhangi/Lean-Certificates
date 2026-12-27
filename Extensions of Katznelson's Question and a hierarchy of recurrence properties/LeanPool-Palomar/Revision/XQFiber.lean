module
public import Revision.XQLate

/-! An open saturation operator for the infinite context relation. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X} [Fact (Distal T)]

def nearSet (T : System X) (V : Set X) : Set X :=
  {x | ∃ y ∈ V, Agree T Set.univ x y}

theorem near_open (hm : T.Minimal) {V : Set X} (h : IsOpen V) :
    IsOpen (nearSet T V) := by
  let A := station hm Set.univ
  have he : nearSet T V = A.send ⁻¹' (A.send '' V) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_image,nearSet,Set.mem_ofPred_eq]
    exact exists_congr fun y => and_congr_right fun _ =>
      (show A.r x y ↔ A.send y = A.send x from (A.same _ _).symm.trans eq_comm)
  rw [he]
  exact (A.opens hm _ h).preimage A.cont

omit [CompactSpace X] [Fact (Distal T)] in
theorem near_self {V : Set X} {x : X} (hx : x ∈ V) : x ∈ nearSet T V :=
  ⟨x,hx,fun _ _ _ _ _ => rfl⟩

def Whole (T : System X) (W : Set X) :=
  ∀ x ∈ W, ∀ y, Agree T Set.univ x y → y ∈ W

omit [CompactSpace X] [Fact (Distal T)] in
theorem whole_near (V : Set X) : Whole T (nearSet T V) := by
  rintro x ⟨z,hz,e⟩ y h
  exact ⟨z,hz,fun I _ u a b => (h I u a b).symm.trans (e I u a b)⟩


end Katznelson.Progression
end
