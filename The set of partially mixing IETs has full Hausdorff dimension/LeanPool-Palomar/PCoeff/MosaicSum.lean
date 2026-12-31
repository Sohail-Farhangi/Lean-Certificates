module

public import PCoeff.MosaicMass

/-! # Summation by parts over a labelled interval row -/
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


theorem telescope (L : List (Fin k)) (hn : L.Nodup)
    (x z : Fin k → ℝ) (g : ℝ → ℝ → ℝ) (a b : ℝ) :
    ∑ i ∈ L.toFinset,
      (g (a+tip L x i) (b+tip L z i) -
        g (a+position L x i) (b+position L z i)) =
      g (a+spanLen L x) (b+spanLen L z) - g a b := by
  induction L generalizing a b with
  | nil => simp [spanLen]
  | cons i L ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    rw [List.toFinset_cons,Finset.sum_insert (by simpa)]
    have he := ih hn (a+x i) (b+z i)
    have ht (u : Fin k → ℝ) : spanLen (i::L) u = u i + spanLen L u := by simp [spanLen]
    simp only [tip,position,↓reduceIte,zero_add,add_zero,ht] at *
    rw [← add_assoc a,← add_assoc b,← sub_add_sub_cancel
      (g (a+x i+spanLen L x) (b+z i+spanLen L z)) (g (a+x i) (b+z i)),
      ← he,add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun j hj ↦ ?_)
    have hji : j ≠ i := fun e ↦ hi (e ▸ List.mem_toFinset.mp hj)
    simp only [hji,↓reduceIte,add_assoc]

end Mosaic

end PMix.Fixed
