module
public import Revision.XQRegions

/-! An open cover of a fiber includes an open saturated neighborhood. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial
variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X} [Fact (Distal T)]

theorem near_closed (hm : T.Minimal) {V : Set X} (h : IsClosed V) :
    IsClosed (nearSet T V) := by
  let A := station hm Set.univ
  have := A.haus hm
  have he : nearSet T V = A.send ⁻¹' (A.send '' V) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_image,nearSet,Set.mem_ofPred_eq]
    exact exists_congr fun y => and_congr_right fun _ =>
      (show A.r x y ↔ A.send y = A.send x from (A.same _ _).symm.trans eq_comm)
  rw [he]
  exact (h.isCompact.image A.cont).isClosed.preimage A.cont

theorem inside (hm : T.Minimal) {x : X} {U : Set X} (hu : IsOpen U)
    (h : ∀ y, Agree T Set.univ x y → y ∈ U) :
    ∃ Z, Region T Z ∧ x ∈ Z ∧ Z ⊆ U := by
  refine ⟨(nearSet T Uᶜ)ᶜ,⟨(near_closed hm hu.isClosed_compl).isOpen_compl,?_⟩,?_,?_⟩
  · intro a ha b e hb
    exact ha (whole_near Uᶜ b hb a ((station hm Set.univ).eqv.symm e))
  · rintro ⟨y,hy,e⟩
    exact hy (h _ e)
  intro y hy
  exact Classical.byContradiction fun hn => hy (near_self hn)


end Katznelson.Progression
end
