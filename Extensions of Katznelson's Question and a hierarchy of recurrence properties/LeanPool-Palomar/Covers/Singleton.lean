module
public import Covers.MinCover
public import Katznelson.ReadOdd

/-! Two consecutive translates suffice in the singleton case, by the alternating factor. -/
@[expose] public section
noncomputable section
namespace Katznelson.Reading
open MeasureTheory Set Filter Topology TopologicalSpace

theorem odd_two (S : Set Profile) (hne : S.Nonempty) (hs : S.Subsingleton) :
    Eleven.consecutive S 2 := by
  obtain ⟨Y,he,⟨π⟩⟩ := binary_factor alt_minimal
    ⟨isClosed_discrete _,isOpen_discrete _⟩ (singleton_nonempty _) alt_no
  refine ⟨odds,by simp [odds],?_,Y,he,?_,?_⟩
  · intro X τ c m a b ne T _ _
    obtain ⟨μ,hμ⟩ := T.ergodic_exists
    exact ⟨⟨fun _ => ⟨μ,hμ⟩,fun x y _ => Subtype.ext (hs x.property y.property)⟩⟩
  case refine_3 =>
    intro y
    obtain ⟨w,hw⟩ := he.1
    obtain ⟨j,rfl⟩ := π.onto w
    obtain ⟨b,rfl⟩ := π.onto y
    have reach : ∃ i : Fin 2, alternating i.val b = j := by
      cases j <;> cases b
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨0,rfl⟩
    obtain ⟨i,rfl⟩ := reach
    exact ⟨i,by rwa [← π.intertwine]⟩
  obtain ⟨p,hp⟩ := hne
  obtain ⟨μ,hμ⟩ := alternating.ergodic_exists
  refine ⟨{
    toFun := fun _ => ⟨_,π.ergodic hμ⟩
    invFun := fun _ => ⟨p,hp⟩
    left_inv := fun q => Subtype.ext (hs hp q.property)
    right_inv := ?_
    continuous_toFun := continuous_const
    continuous_invFun := continuous_const }⟩
  intro ν
  obtain ⟨ρ,hρ,hν⟩ := π.lift_invariant (ν:=ν.val) ν.property.1
  rw [finite_unique _ alt_minimal hμ hρ] at hν
  exact Subtype.ext hν

end Katznelson.Reading
end
