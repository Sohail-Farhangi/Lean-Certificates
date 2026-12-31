module

public import PCoeff.BulkSelect

/-! # Combining lower deficit estimates for all four dimension functions -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}


open Peak

def FloorBound (k : ℕ) := ∃ c : ℝ, 0 < c ∧ ∀ g, AtLeast k (P k g) c ∧ AtLeast k (D k g) c

theorem four_lower (hk : 4 ≤ k) {c : ℝ} (h : AtLeast k (P k false) c)
    (g : Bool) : AtLeast k (P k g) c ∧ AtLeast k (D k g) c := by
  have hf {F : ℝ → ℝ≥0∞} (hh : ∀ u, F u ≤ P k false u) : AtLeast k F c := by
    intro t ht ht'
    filter_upwards [h t ht ht'] with u hu
    exact (ENNReal.toReal_mono (P_ne_top (by omega)) (hh _)).trans hu
  have hh (u) : P k g u ≤ P k false u := by
    cases g
    · exact le_rfl
    exact dimension_genuine_le _ _ _
  exact ⟨hf hh,hf fun u ↦ (D_le_P k g u).trans (hh u)⟩

theorem floor_select (hk : 4 ≤ k) (S : Peak.Index k → Section k) (R : Peak.Index k → Orders k)
    (hr : ∀ i, i.val ∈ R i) (hu : ∀ i, (S i).Cover (R i))
    (h : ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ t, 0 < t → t < c → (S i).belowOne t) :
    FloorBound k := by
  choose c hc using h
  obtain ⟨_,i,_⟩ := (peak hk).exists
  obtain ⟨m,_,hm⟩ := Finset.exists_min_image Finset.univ c
    ⟨i,Finset.mem_univ _⟩
  have hh (j) : AtLeast k (fun u ↦ inClass (R j) false (pm u)) (c m) := by
    apply (S j).upper_loss _ hk (hu j)
    exact fun t ht ht' ↦ (hc j).2 t ht (ht'.trans_le (hm j (Finset.mem_univ _)))
  refine ⟨c m,(hc m).1,four_lower hk ?_⟩
  intro t ht ht'
  have hi := eventually_all.mpr (fun i ↦ hh i t ht ht')
  filter_upwards [hi,winner R hk hr] with u hu hw
  obtain ⟨i,hi⟩ := hw
  rw [hi]
  exact hu i

end Prism
end PMix.Fixed
