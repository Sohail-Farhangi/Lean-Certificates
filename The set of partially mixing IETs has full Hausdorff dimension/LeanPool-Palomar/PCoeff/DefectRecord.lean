module

public import PCoeff.DefectCompare
public import PCoeff.DefectPassages
public import PCoeff.DefectRoom
public import PCoeff.EdgeJump

/-! # A pair of equal suspension points gives an actual finite itinerary -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

variable (h : Room m x z d g) (Z : Floor W p x z d P)

omit [MeasurableEq X] [IsFiniteMeasure μ]
include h Z


def records (p : Rows (Fin k)) (x z : Fin k → ℝ) (s t r : ℝ)
    (w : List (Fin k)) :=
  first s r ∈ base x ∧ last s r ∈ base x ∧ w ≠ [] ∧
    follows p x w (first s r) (last s r) ∧ cost (height p z) w = t

variable {r : ℝ} {q : X}

theorem Room.record (hs : |s| ≤ d) (ht : 0 < t) (hr : r ∈ base x) (hl : d ≤ r)
    (hp : ∀ a ∈ Icc 0 d, W.H.move (-a) q = P (r-a) y)
    (he : q ∈ seek W s t) : ∃ w, records p x z s t r w := by
  have h₁ : first s r ∈ base x :=
    ⟨sub_nonneg.mpr (max_le ((le_abs_self s).trans (hs.trans hl))
      (h.pos.le.trans hl)),(first_le _ _).trans_lt hr.2⟩
  have h₂ : last s r ∈ base x :=
    ⟨sub_nonneg.mpr (max_le ((neg_le_abs s).trans (hs.trans hl))
      (h.pos.le.trans hl)),(last_le _ _).trans_lt hr.2⟩
  have h₃ (i : Fin k) : d ≤ height p z i := by
    rw [height_roof]
    exact le_trans (by linarith [h.small,h.good]) (h.tall i)
  obtain ⟨N,hN⟩ := exists_nat_gt (t/d)
  obtain ⟨w,hw,hc⟩ := Z.passages h₁ h₂ h₃ ht.le ((div_lt_iff₀ h.pos).mp hN)
    ((Z.compare hs hp).mp he)
  refine ⟨w,h₁,h₂,?_,hw,hc⟩
  rintro rfl
  simp [cost,vector,visits,dotProduct] at hc
  exact ht.ne hc

end Defect

end PMix.Fixed
