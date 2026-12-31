module

public import PCoeff.Minimum

/-! # The minimum-loss formula with arbitrary original orders -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}

namespace Partition
variable (A : Partition k) (S : A.index → Section k) {c : ℝ}

theorem global_losses (hc : 0 < c) (hk : 4 ≤ k)
    (h : ∀ i, AtLeast k (fun u ↦ inClass (A.cls i) false (pm u)) c)
    (hw : AtMost k (D k true) c) :
    ∀ g, Expansion k (P k g) c ∧ Expansion k (D k g) c := by
  apply four hk hc
  · intro t ht ht'
    have hi := eventually_all.mpr (fun i ↦ h i t ht ht')
    filter_upwards [hi,unit_small] with u hu hunit
    have he := A.formula (g:=false) (F:=pm u) (fun _ h ↦ ⟨u,hunit.1,hunit.2,h⟩)
    let f := fun i ↦ inClass (A.cls i) false (pm u)
    obtain ⟨i,_,hm⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    have hi : P k false u = f i := he.trans (le_antisymm
      (iSup_le fun j ↦ hm j (Finset.mem_univ j)) (le_iSup f i))
    rw [hi]
    exact hu i
  exact hw

theorem any_minimum (hk : 4 ≤ k) (hu : ∀ i, (S i).Cover (A.cls i))
    (L : Leading A S) (hg : ∀ i ∈ L.good, (S i).Insert Set.univ true) :
    ∃ i ∈ L.good, (∀ j ∈ L.good, L.constant i ≤ L.constant j) ∧
      ∀ g, Expansion k (P k g) (L.constant i) ∧ Expansion k (D k g) (L.constant i) := by
  classical
  obtain ⟨i,hi,hm⟩ := Finset.exists_min_image L.good L.constant L.some_good
  refine ⟨i,hi,hm,A.global_losses (L.positive i hi) hk ?_ ?_⟩
  · intro j
    apply (S j).upper_loss _ hk (hu j)
    intro t ht htc
    by_cases hj : j ∈ L.good
    · exact L.high j hj t ht (htc.trans_le (hm j hj))
    exact L.discard j hj t ht
  have hw := (S i).lower_loss _ hk (L.positive i hi) (hg i hi) (L.low i hi)
  simp only [all_orders] at hw
  exact hw

end Partition
end PMix.Fixed
