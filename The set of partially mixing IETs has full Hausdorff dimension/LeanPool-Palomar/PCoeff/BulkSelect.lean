module

public import PCoeff.PeakMinimum
public import PCoeff.PrismOrigin

/-! # Independent witnesses for the upper and lower bounds -/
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

def Budget (S : Section k) (c : ℝ) :=
  0 < c ∧ (∀ t, 0 < t → t < c → S.belowOne t) ∧ AtMost k (D k true) c

theorem select (hk : 4 ≤ k) (S : Peak.Index k → Section k) (R : Peak.Index k → Orders k)
    (hr : ∀ i, i.val ∈ R i) (hu : ∀ i, (S i).Cover (R i))
    (h : ∀ i, ∃ c, Budget (S i) c) :
    ∃ c : ℝ, 0 < c ∧ ∀ g, Expansion k (P k g) c ∧ Expansion k (D k g) c := by
  choose c hc using h
  obtain ⟨_,i,_⟩ := (peak hk).exists
  obtain ⟨m,_,hm⟩ := Finset.exists_min_image Finset.univ c
    ⟨i,Finset.mem_univ _⟩
  refine ⟨c m,(hc m).1,global_losses R hr (hc m).1 hk ?_ (hc m).2.2⟩
  intro j
  apply (S j).upper_loss _ hk (hu j)
  exact fun t ht hh ↦ (hc j).2.1 t ht (hh.trans_le (hm j (Finset.mem_univ _)))

end Prism
end PMix.Fixed
