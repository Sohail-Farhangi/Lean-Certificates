module

public import PCoeff.GlobalLoss
public import PCoeff.Tilt

/-! # Selection of the minimizing component -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}
namespace Partition
variable (A : Partition k) (S : A.index → Section k)


/-- The finite list may include several orders representing a given
component. Noncandidates must have a strictly larger order of loss. -/
structure Leading (A : Partition k) (S : A.index → Section k) where
  good : Finset A.index
  some_good : good.Nonempty
  constant : A.index → ℝ
  positive : ∀ i ∈ good, 0 < constant i
  high : ∀ i ∈ good, ∀ t, 0 < t → t < constant i → (S i).belowOne t
  low : ∀ i ∈ good, ∀ t, constant i < t → (S i).aboveOne t
  discard : ∀ i ∉ good, ∀ t : ℝ, 0 < t → (S i).belowOne t

theorem minimum (hk : 4 ≤ k) (hu : ∀ i, (S i).Cover (A.cls i))
    (L : Leading A S) (hg : ∀ i ∈ L.good, (S i).Insert (A.cls i) true) :
    ∃ i ∈ L.good, (∀ j ∈ L.good, L.constant i ≤ L.constant j) ∧
      ∀ g, Expansion k (P k g) (L.constant i) ∧ Expansion k (D k g) (L.constant i) := by
  classical
  obtain ⟨i,hi,hm⟩ := Finset.exists_min_image L.good L.constant L.some_good
  refine ⟨i,hi,hm,A.losses (L.positive i hi) hk ?_ ?_⟩
  · intro j
    apply (S j).upper_loss _ hk (hu j)
    intro t ht htc
    by_cases hj : j ∈ L.good
    · exact L.high j hj t ht (htc.trans_le (hm j hj))
    exact L.discard j hj t ht
  exact ⟨i,(S i).lower_loss _ hk (L.positive i hi) (hg i hi) (L.low i hi)⟩

end Partition
end PMix.Fixed
