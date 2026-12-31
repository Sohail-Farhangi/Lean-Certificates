module

public import PCoeff.TrailTray

/-! # The tagged sectors cover all possible radii -/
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

variable {f : Fin k → ℕ} {N₀ : ℕ}


theorem tray_cover (p : Rows (Fin k)) (R : ℝ) :
    tray p R ⊆ ⋃ n : ℕ, heap p R n := by
  rintro ⟨x,z⟩ ⟨⟨j,hj⟩,ha⟩
  change |x j| ≤ 1 at hj
  choose f hf hu using fun i ↦ dyad_point (x i)
  obtain ⟨n,hn,he⟩ := marked_level f j
  let g : Labels k n := fun i ↦ ⟨f i,hn i⟩
  have hh : f j = 0 := by
    have ht := hf j
    rw [max_eq_left hj] at ht
    by_contra! he'
    exact (one_lt_pow₀ (show (1:ℝ) < 2 by norm_num) he').not_ge ht
  have hf' (m : Fin k) (a : ℝ) (h : |a| * max 1 |x m| ≤ R) : |a| ≤ shortSide R f m :=
    (le_div_iff₀ (by positivity : (0:ℝ) < 2^f m)).mpr
      ((mul_le_mul_of_nonneg_left (hf m) (abs_nonneg a)).trans h)
  refine mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨g,?_,⟨j,hh⟩,he⟩⟩
  change (x,z) ∈ sector p R f
  refine ⟨chest_in.mpr fun m ↦ (le_max_right _ _).trans (hu m).le,
    chest_in.mpr fun m ↦ hf' m _ (ha m).1,fun m _ ↦ ?_⟩
  exact ⟨hf' m _ (ha m).2.1,hf' m _ (ha m).2.2⟩

theorem tray_finite (hp : p.Valid) (ho : (interior (cone p)).Nonempty) (hr : 0 ≤ R) :
    volume (tray p R) < ∞ := by
  refine lt_of_le_of_lt ((measure_mono (tray_cover p R)).trans
    ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum (heap_bound hp ho hr)))) ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by unfold countCost; positivity)
    (count_summable k R)]
  exact ENNReal.ofReal_lt_top

end Strand

end Hinge

end Prism
end PMix.Fixed
