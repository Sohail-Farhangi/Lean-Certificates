module
public import Revision.XI2Tower
public import Revision.XRTheoremB

/-! Exact finite rank in both the measure and topological senses, on precisely the same witness and the same times. -/
@[expose] public section
noncomputable section
namespace Katznelson.Revised
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Drive Hull Lifting Paper
open scoped Stack

def RankObstruction (n : ℕ) (D : Set ℕ) : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
    (_ : MeasurableSpace X) (_ : BorelSpace X)
    (T : X ≃ₜ X) (U : Set X) (μ : ProbabilityMeasure X)
    (he : (action T).ErgodicLaw μ),
    Strict T ∧ Distal (action T) ∧ ExactRank (n+1) (action T) ∧
      IsOpen U ∧ U.Nonempty ∧ missed T D U ∧ Ergodic T (μ:Measure X) ∧
      CompactHeight (n+1) (measured he.1) ∧ ¬ Mixture (FiniteRank n) (measured he.1)

theorem paperB {n : ℕ} (hn : 0 < n) :
    ∃ D : Set ℕ, 0 ∉ D ∧
      (∀ Y, Mixture (FiniteRank n) Y → AdmissibleReturns D Y) ∧
      (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
        (T : System X), T.Minimal → RankLE n T → OpenReturns D T) ∧
      RankObstruction n D := by
  obtain ⟨R,g,h0,hp,ho,_,hg,hr,hno,μ,he,hi,hl⟩ := Lifting.fullB hn
  unfold System.Recurrent at hno
  push Not at hno
  obtain ⟨U,hU,hu,hm⟩ := hno
  refine ⟨R,h0,fun Y h => hp Y (h.components.mono fun _ e => e.skew),ho,
    Stack.X n, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    g.home,U,μ,he,hg,rank_distal hr.1,hr,hU,hu,?_,(Paper.ergodic_iff _ _).mp he,hi,?_⟩
  · intro j hj
    by_contra hh
    exact hm ((returns_iff _ _ _).mpr ⟨j,hj,Nat.pos_of_ne_zero (fun e => h0 (e ▸ hj)),
      Set.nonempty_iff_ne_empty.mpr hh⟩)
  exact fun h => hl (h.components.mono fun _ e => e.skew)


end Katznelson.Revised
end
