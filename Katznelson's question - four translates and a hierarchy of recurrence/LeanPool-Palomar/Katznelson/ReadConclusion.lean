module
public import Katznelson.ReadLabels
public import Katznelson.ReadName

/-! Section 13, conclusion from available finite diagrams and a labeled minimal witness. Existence of these inputs is a separate obligation. -/
@[expose] public section
noncomputable section
namespace Katznelson.Reading
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [MetrizableSpace X] [Nonempty X] {P : Lens X}
    {T : System X} {D : Archive} {L : ℕ → ℕ} {S : Set Profile} {W : Reader P T D L}

theorem conclusion (hS : IsClosed S) (hm : T.Minimal)
    (h0 : 0 ∉ D.forbidden) (hr : D.Repeats)
    {η : ℕ → ℝ≥0∞} (hη : ∑' i, η i ≠ ∞) (h : ∀ p ∈ S, Available D L η p)
    (H : Labels W S) (rule : P.Rule D T)
    {U : Set X} (hu : IsClopen U) (hn : U.Nonempty)
    (e : ¬ T.Returns D.forbidden U) : Prescribes D.forbidden S := by
  obtain ⟨Y,ha,⟨π⟩⟩ := binary_factor hm hu hn e
  choose f hf hf' using fun p : S => force D T p.val L hη (h p.val p.property)
  have nh : ¬ Y.act.Recurrent D.forbidden :=
    fun he => ha.2 (he _ Y.clopen.isOpen ha.1)
  refine ⟨h0,?_,Y,ha,H.transport rule hr hS π Y.minimal h0 nh f hf hf'⟩
  intro Z τ c m a b ne U hmin hbad
  exact force_cardinal hmin hbad h0 hr hη h

end Katznelson.Reading
end
