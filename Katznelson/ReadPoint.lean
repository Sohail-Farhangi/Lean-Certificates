module
public import Katznelson.TheoremA
public import Katznelson.ReadTriggers

/-! The singleton case needs no new diagrams: the witness in Theorem A suffices and even retains the sharp cover threshold. -/
@[expose] public section
noncomputable section
namespace Katznelson.Reading
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

theorem point_case (S : Set Profile) (hne : S.Nonempty) (hs : S.Subsingleton) :
    ∃ R, Prescribes R S ∧ Bohr R ∧ ChromaticNumber R 4 := by
  obtain ⟨R,Y,hw⟩ := bohr_corollary
  refine ⟨R,⟨hw.1,?_,Y,hw.2.2.2.2.2,?_⟩,hw.2.2.1,hw.exactly_four⟩
  · intro X τ c m a b ne T _ _
    obtain ⟨μ,hμ⟩ := T.ergodic_exists
    exact ⟨⟨fun _ => ⟨μ,hμ⟩,fun x y _ => Subtype.ext (hs x.property y.property)⟩⟩
  obtain ⟨p,hp⟩ := hne
  obtain ⟨μ,hμ⟩ := Y.act.ergodic_exists
  refine ⟨{
    toFun := fun _ => ⟨μ,hμ⟩
    invFun := fun _ => ⟨p,hp⟩
    left_inv := fun q => Subtype.ext (hs hp q.property)
    right_inv := fun ν => Subtype.ext (hw.2.2.2.1.unique hμ.1 ν.property.1)
    continuous_toFun := continuous_const
    continuous_invFun := continuous_const }⟩

end Katznelson.Reading
end
