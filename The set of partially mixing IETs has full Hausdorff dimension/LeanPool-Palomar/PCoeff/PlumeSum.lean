module

public import PCoeff.PlumeChunk

/-! # Disjoint profile decomposition at a fixed scale -/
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

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

namespace Plume
open Cavity
variable {D : ProbeSpace k}

variable {f g : Fin k → ℕ} {N₀ : ℕ}

variable {P : Plan k}

theorem split_chunk (i : Fin k) (W : Set (Joint k)) : ⋃ n, chunk W n = W := by
  simp only [chunk,← inter_iUnion,iUnion_disjointed,bins_cover i,inter_univ]

theorem apart (W : Set (Joint k)) : Pairwise (Function.onFun Disjoint (chunk W)) :=
  fun _ _ hn ↦ (disjoint_disjointed (bins k) hn).mono inter_subset_right inter_subset_right

theorem split_sum (i : Fin k) {W : Set (Joint k)} (hw : MeasurableSet W)
    (hb : ∀ n, volume (chunk W n) ≤ ENNReal.ofReal (Cavity.cost k n)) :
    ∑' n, volume.real (chunk W n) = volume.real W := by
  have hh (n) : volume (chunk W n) ≠ ∞ := ((hb n).trans_lt ENNReal.ofReal_lt_top).ne
  have hl : Summable (fun n ↦ volume.real (chunk W n)) := by
    apply Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) _ (converges k)
    intro n
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb n)).trans_eq
      (ENNReal.toReal_ofReal (by unfold Cavity.cost; positivity))
  have he : ENNReal.ofReal (∑' n, volume.real (chunk W n)) = volume W := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hl]
    simp only [measureReal_def,ENNReal.ofReal_toReal (hh _)]
    exact (measure_iUnion (apart W) (chunk_meas hw)).symm.trans (congrArg volume (split_chunk i W))
  rw [measureReal_def,← he,ENNReal.toReal_ofReal (tsum_nonneg fun _ ↦ measureReal_nonneg)]

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed
