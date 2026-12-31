module

public import PCoeff.FogGauge

/-! # Separating the only large flag of each row -/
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


def RowControl (A : List (Fin k)) (z : Fin k → ℝ) (T d : ℝ) (i : Fin k) :=
  |position A z i| ≤ T ∧ ∀ j, j ≠ i → |position A z j| ≤ d

variable {T : ℝ}

theorem controlled (A : List (Fin k)) (i : Fin k) (hd : 0 ≤ d) (h : RowControl A z T d i) :
    ‖omitFlag A i z‖ ≤ d := by
  rw [pi_norm_le_iff_of_nonneg hd]
  intro j
  rw [omit_at,Real.norm_eq_abs]
  split
  · simpa using hd
  next hj => exact h.2 j hj

theorem focus (hk : 1 ≤ k) (A : List (Fin k)) (h : ∀ i, |position A z i| ≤ T)
    (hh : ∀ i j, i ≠ j → min |position A z i| |position A z j| ≤ d) :
    ∃ i, RowControl A z T d i := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ |position A z i|) Finset.univ_nonempty
  refine ⟨i,h i,fun j hj ↦ ?_⟩
  simpa only [min_eq_left (hi j (Finset.mem_univ j))] using hh j i hj

end Strand

end Hinge

end Prism
end PMix.Fixed
