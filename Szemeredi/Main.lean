module
public import Szemeredi.GraphInsert
public import Szemeredi.Appendix

/-! # The mixed recurrence theorem in every length and the comparison bound -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Szemeredi

universe u v

/-- Unconditional realization of the limiting multiple self-joining. -/
theorem seed_realization (k : ℕ) : Seeds.Realizable k :=
  (Graph.Suffix.extend_rows k).realizable

/-- Idempotent recurrence on the single universal symbolic system. -/
theorem symbolic_recurrence (k : ℕ) : IdempotentRecurrence k :=
  (Graph.Suffix.extend_rows k).recurrence

/-- The mixed theorem. All numerical witnesses precede the group and system. -/
theorem mixed_szemeredi (k : ℕ) (δ : ℝ) (hd : 0 < δ) : UniformMixed.{u,v} k δ :=
  (Graph.Suffix.extend_rows k).mixed δ hd

/-- Both positive and uniformly large intersections have the mixed property. -/
theorem mixed_corners (k : ℕ) (δ : ℝ) (hd : 0 < δ) : UniformCorners.{u} k δ :=
  (Graph.Suffix.extend_rows k).corners δ hd

namespace Simplex
attribute [local instance] Ultrafilter.semigroup

theorem comparison (k : ℕ) : Comparison k :=
  comparison_of_insertion (Graph.Suffix.extend_rows k)

/-- Proposition A.1 and the idempotent limit assertion, for all groups. -/
theorem quantitative_recurrence {k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {G : Type u} [Group G] {X : Type v} [MeasurableSpace X] (P : PSystem k G X)
    {A : Set X} (ha : MeasurableSet A) (hm : δ ≤ P.μ.real A)
    (p : Ultrafilter G) (hp : p*p = p) :
    ∃ c : ℝ, Tendsto (P.corr A) p (𝓝 c) ∧ envelope k δ ≤ c ∧
      δ / (2-δ) * removal k (δ/2) ≤ envelope k δ ∧ 0 < δ / (2-δ) * removal k (δ/2) :=
  (comparison k).proposition hδ P ha hm p hp

end Simplex
end Szemeredi
