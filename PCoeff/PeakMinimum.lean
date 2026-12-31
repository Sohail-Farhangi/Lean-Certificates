module

public import PCoeff.PeakPressure
public import PCoeff.MinimumOld

/-! # The minimum among the full-dimension orders -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}

namespace Peak
open scoped Classical
variable (S : Index k → Section k) (R : Index k → Orders k) {c : ℝ}

structure Leading (S : Index k → Section k) where
  good : Finset (Index k)
  some_good : good.Nonempty
  constant : (Index k) → ℝ
  positive : ∀ i ∈ good, 0 < constant i
  high : ∀ i ∈ good, ∀ t, 0 < t → t < constant i → (S i).belowOne t
  low : ∀ i ∈ good, ∀ t, constant i < t → (S i).aboveOne t
  discard : ∀ i ∉ good, ∀ t : ℝ, 0 < t → (S i).belowOne t

theorem global_losses (hr : ∀ i, i.val ∈ R i) (hc : 0 < c) (hk : 4 ≤ k)
    (h : ∀ i, AtLeast k (fun u ↦ inClass (R i) false (pm u)) c)
    (hw : AtMost k (D k true) c) :
    ∀ g, Expansion k (P k g) c ∧ Expansion k (D k g) c := by
  apply four hk hc
  · intro t ht ht'
    have hi := eventually_all.mpr (fun i ↦ h i t ht ht')
    filter_upwards [hi,winner R hk hr] with u hu hw
    obtain ⟨i,hi⟩ := hw
    rw [hi]
    exact hu i
  exact hw

theorem minimum (hr : ∀ i, i.val ∈ R i) (hk : 4 ≤ k) (hu : ∀ i, (S i).Cover (R i))
    (L : Leading S) (hg : ∀ i ∈ L.good, (S i).Insert Set.univ true) :
    ∃ i ∈ L.good, (∀ j ∈ L.good, L.constant i ≤ L.constant j) ∧
      ∀ g, Expansion k (P k g) (L.constant i) ∧ Expansion k (D k g) (L.constant i) := by
  classical
  obtain ⟨i,hi,hm⟩ := Finset.exists_min_image L.good L.constant L.some_good
  refine ⟨i,hi,hm,global_losses R hr (L.positive i hi) hk ?_ ?_⟩
  · intro j
    apply (S j).upper_loss _ hk (hu j)
    intro t ht htc
    by_cases hj : j ∈ L.good
    · exact L.high j hj t ht (htc.trans_le (hm j hj))
    exact L.discard j hj t ht
  have hw := (S i).lower_loss _ hk (L.positive i hi) (hg i hi) (L.low i hi)
  simp only [all_orders] at hw
  exact hw

end Peak
end PMix.Fixed
