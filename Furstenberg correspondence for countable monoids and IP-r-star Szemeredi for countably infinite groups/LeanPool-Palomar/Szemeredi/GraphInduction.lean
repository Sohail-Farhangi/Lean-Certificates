module
public import Szemeredi.GraphBase
public import Szemeredi.Threshold

@[expose] public section
noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology RealInnerProductSpace
namespace Szemeredi.Graph
open Backward

/-! # The row induction and passage to uniform mixed recurrence -/

namespace Suffix
attribute [local instance] Ultrafilter.semigroup

variable {k d a : ℕ} (μ : ProbabilityMeasure (ShiftSpace k)) (p : Ultrafilter Gamma)

/-- The state before the next physical axis is used. -/
def Reached (a d : ℕ) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : TopologicalSpace Y)
    (_ : BorelSpace Y) (_ : CompactSpace Y) (_ : SecondCountableTopology Y)
    (_ : MetrizableSpace Y) (_ : StandardBorelSpace Y) (D : DiagramAt k d Y),
    Nonempty (Level D μ a) ∧ valid D p a 0

/-- A single identity-row insertion, with all old motions already changed
by the next axis. The new family is explicitly required to have the
old physical motions on its last d positions. -/
def Insertion : Prop :=
  ∀ {d a : ℕ}, 0 < d → a+d = k →
    ∀ {Y : Type} [MeasurableSpace Y] [TopologicalSpace Y]
      [BorelSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [MetrizableSpace Y] [StandardBorelSpace Y]
      {D : DiagramAt k d Y},
      Level D μ a → valid D p a 1 → Reached μ p a (d+1)

variable {μ p}

theorem begin_level (h : ShiftInvariant μ) (p : Ultrafilter Gamma) : Reached μ p k 1 :=
  ⟨ShiftSpace k,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,basic μ,⟨initial h k⟩,first_valid μ p k⟩

theorem Reached.step (g : Insertion μ p) (hd : 0 < d) (hk : a+d = k)
    (r : Reached μ p (a+1) d) : Reached μ p a (d+1) := by
  obtain ⟨Y,m,t,bo,co,sc,me,sb,D,⟨H⟩,h⟩ := r
  exact g hd hk H.trim (H.prepend h)

theorem Reached.final (g : Insertion μ p) (hd : 0 < d) (hk : a+d = k+1)
    (r : Reached μ p a d) : Reached μ p 0 (k+1) := by
  induction a generalizing d with
  | zero =>
    rw [Nat.zero_add] at hk
    exact hk ▸ r
  | succ a ih =>
    exact ih (d := d+1) (by omega) (by omega) (r.step g hd (by omega))

/-- Construct a seed model from insertion and the independent-seed
representation of a finite hierarchical pair. -/
theorem seed_of_insertion (h : ShiftInvariant μ) (g : Insertion μ p)
    (hs : ∀ {Y : Type} [MeasurableSpace Y] [StandardBorelSpace Y]
        {ρ ω : ProbabilityMeasure (Cell (Face (k+1)) Y)},
      Hierarchy ρ ω → Realization ρ ω) :
    Seeds.SeedModel μ p := by
  obtain ⟨Y,m,t,bo,co,sc,me,sb,D,⟨H⟩,hn⟩ := (begin_level h p).final g one_pos rfl
  exact Diagram.seeds h H.diagonal (hs H.hierarchy) endpoint hn

end Suffix
end Szemeredi.Graph
