module

public import PCoeff.TrailLarge
public import PCoeff.TrailInflate

/-! # All normalized fan windows lie in a common finite-volume tray -/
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

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}


theorem Shard.hold (H : Shard p i j w a u x z) (L : Fan p i j w)
    (ha : 0 < a) (hu : 0 < u) (he : x = stretch j w a u X) :
    (X,pinch i w (a/u) z) ∈ tray p (4*((k:ℝ)+1)) := by
  have ht (m) : x m = ratios j w a u m * X m := by rw [he,stretch_at]
  have hw : |X w| ≤ 1 := by
    have h := H.wide
    rw [ht,ratios,ite_eq_left rfl,mem_Ioc] at h
    exact abs_le.mpr ⟨by linarith,by linarith⟩

  have hj : |X j| ≤ 4 := by
    have h := H.small
    have hh := H.positive j
    rw [ht,ratios,ite_eq_right L.apart.2.symm,ite_eq_left rfl] at h hh
    rw [abs_of_pos (pos_of_mul_pos_right hh hu.le)]
    exact le_of_mul_le_mul_left (h.trans_eq (mul_comm ..)) hu
  have hi : |X i| ≤ 4 := by
    have h := H.scale
    rw [ht,ratios,ite_eq_right L.ne,ite_eq_right L.apart.1,mem_Ioc] at h
    rw [abs_of_pos (pos_of_mul_pos_right (ha.trans h.1) ha.le)]
    exact le_of_mul_le_mul_left (by linarith) ha
  refine ⟨⟨w,hw⟩,fun m ↦ ?_⟩
  by_cases h : m = i ∨ m = j ∨ m = w
  · apply flag_short L.valid (H.control L ha hu)
    rcases h with rfl|rfl|rfl
    · exact hi
    · exact hj
    exact hw.trans (by norm_num)
  simp only [not_or] at h
  exact H.large L ha hu h.1 h.2.1 h.2.2 (by rw [ht,ratios,ite_eq_right h.2.2,ite_eq_right h.2.1])

theorem shard_pre (L : Fan p i j w) (ha : 0 < a) (hu : 0 < u) :
    inflate i j w a u ⁻¹' {y | Shard p i j w a u y.1 y.2} ⊆ tray p (4*((k:ℝ)+1)) := by
  rintro ⟨X,v⟩ h
  change Shard p i j w a u (stretch j w a u X) (pinch i w (u/a) v) at h
  have he := h.hold L ha hu rfl
  rwa [← inv_div,pinch_inverse i w (div_pos hu ha).ne'] at he

end Strand

end Hinge

end Prism
end PMix.Fixed
