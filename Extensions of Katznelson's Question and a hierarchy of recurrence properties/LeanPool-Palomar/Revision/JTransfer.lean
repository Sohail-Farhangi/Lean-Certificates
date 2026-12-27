module
public import Revision.JStructure
public import Revision.RTheoremB

/-! Simultaneous admissible open-set returns with the correct minimality and rank hypotheses. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Drive Hull

def OpenReturns {X : Type} [TopologicalSpace X] (R : Set ℕ) (T : System X) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∀ (k : ℕ) (q : Fin k → Time),
    (∀ i, Admissible (q i)) → ∀ L : ℕ, ∃ t ∈ R, L < t ∧ ∃ x ∈ U, ∀ i, T (q i t) x ∈ U

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
  {T : System X} {R : Set ℕ}

theorem open_transfer [MeasurableSpace X] [BorelSpace X] (ht : T.Minimal)
    (h : ∀ μ : ProbabilityMeasure X, ∀ he : T.ErgodicLaw μ,
      AdmissibleReturns R (measured he.1)) : OpenReturns R T := by
  intro U ho hn k q hq L
  have : Nonempty X := hn.to_subtype.map Subtype.val
  obtain ⟨μ,he⟩ := T.ergodic_exists
  obtain ⟨t,hr,hL,_,hm⟩ := h μ he _ (positive_open ht he.1 ho hn) k q hq L
  obtain ⟨x,hx⟩ := nonempty_of_measure_ne_zero hm.ne'
  obtain ⟨hu,hh⟩ := (measured he.1).mem.mp hx
  exact ⟨t,hr,hL,x,hu,fun i => hh _ ⟨i,rfl⟩⟩

theorem distal_open (h : ∀ Y, ByComponents SkewTower Y → AdmissibleReturns R Y)
    (ht : T.Minimal) (hd : Distal T) : OpenReturns R T := by
  let : MeasurableSpace X := borel _
  let : BorelSpace X := ⟨rfl⟩
  exact open_transfer ht fun _ he => h _ (by_self (skew_of_distal hd ht he))

theorem finite_open {n : ℕ} (h : ∀ Y, ByComponents (SkewRank n) Y → AdmissibleReturns R Y)
    (ht : T.Minimal) (hr : RankLE n T) : OpenReturns R T := by
  let : MeasurableSpace X := borel _
  let : BorelSpace X := ⟨rfl⟩
  exact open_transfer ht fun _ he => h _ (by_self ⟨n,le_rfl,finite_skew hr ht he⟩)

end Katznelson.Lifting
end
