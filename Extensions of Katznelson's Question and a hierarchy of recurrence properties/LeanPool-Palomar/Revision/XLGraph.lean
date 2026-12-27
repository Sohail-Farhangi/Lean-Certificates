module
public import Revision.XLPairs

/-! Lemma 16.2(1) directly for two sequences of labeled directed graphs. Countability and injectivity of the labeling-group representation are unnecessary. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

variable {G D : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] [Group D]
    {T J : G} {φ : D →* G} {Z Y : Process}

theorem printed16_2_graph (s : SkewStep Z Y) (hz : Z.Ergodic)
    (hg : ∀ d : D, Good T Z (φ d)) (A B : ℕ → Labeled D)
    (ha : ∀ q, ∀ᶠ n in atTop, (A n).Above q)
    (hb : ∀ q, ∀ᶠ n in atTop, (B n).Above q)
    (hc : JointEdges A B φ J) : Good T Y J :=
  skew16_2_graph s hz hg (pairs_of_edges A B ha hb hc)


end Katznelson.Lifting
end
