module

public import PCoeff.MosaicMass

/-! # Transport of cumulative measure under a partial translation -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}


theorem translate (h : ∀ t ∈ Ico a b, t+c ∈ F ↔ t ∈ G) :
    share F (Ico (a+c) (b+c)) = share G (Ico a b) := by
  have he : G ∩ Ico a b = (fun t ↦ t+c) ⁻¹' (F ∩ Ico (a+c) (b+c)) := by
    ext t
    simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_Ico,
      add_le_add_iff_right,add_lt_add_iff_right]
    exact and_congr_left (fun ht ↦ (h _ ht).symm)
  rw [share,share,he,measureReal_def,measureReal_def,measure_preimage_add_right]

theorem drift (hg : MeasurableSet G) (hf : MeasurableSet F)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b)
    (h : ∀ t ∈ Ico a b, t+c ∈ F ↔ t ∈ G) :
    mass F (b+c) - mass F (a+c) = mass G b - mass G a := by
  rw [mass_diff hf (add_nonneg ha hc) (by gcongr),mass_diff hg ha hab,translate h]

end Mosaic

end PMix.Fixed
