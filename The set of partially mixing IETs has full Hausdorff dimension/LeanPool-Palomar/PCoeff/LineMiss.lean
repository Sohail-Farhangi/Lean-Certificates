module

public import PCoeff.LineSupport

/-! # Evaluating and bounding the missing length of a flag -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Pencil
open PMix.Rauzy Suspend PMix.Fixed.Clock Edge Matrix Finset
open scoped Matrix Classical
variable {k m n N : ℕ} {p : Rows (Fin k)} {i j : Fin k}
  {x y z v : Fin k → ℝ} {s t : ℝ} {L u w : List (Fin k)}
  {a b : Fin k → ℤ} {F G : (Fin k → ℝ) → ℝ}

open PMix.Fixed.Clock.Score
variable {D : Finset (List (Fin k))}


def miss (p : Rows (Fin k)) (v : Fin k → ℝ) (L : List (Fin k)) (i : Fin k)
    (x : Fin k → ℝ) := x i - shareAt p v L i x

theorem miss_range (p : Rows (Fin k)) (hx : ∀ i, 0 < x i) (v : Fin k → ℝ)
    (L : List (Fin k)) (i : Fin k) :
    miss p v L i x ∈ Set.Icc (0:ℝ) (x i) := by
  have h : shareAt p v L i x ≤ x i := by
    have he : volume (piece L x i) ≠ ∞ := by simp [piece]
    refine (measureReal_mono (Set.inter_subset_right (s:=good p x v (p.jump x ⬝ᵥ v))) he).trans_eq ?_
    simp [piece,measureReal_def,Real.volume_Ico,(hx i).le]
  exact ⟨sub_nonneg.mpr h,sub_le_self _ measureReal_nonneg⟩

theorem upper_support (hp : Standard p) (hx : ∀ i, 0 < x i)
    (hn : ∀ w ∈ eligible p v, w.length ≤ N) (hL : L.length+1 ≤ fee p) (i : Fin k) :
    ∃ F, Line (1+rate p N) F ∧ miss p v L i x = F x ∧
      ∀ y, (∀ j, 0 < y j) → miss p v L i y ≤ F y := by
  obtain ⟨F,hf,hx,hg⟩ := lower_support hp hx hn hL i
  exact ⟨_,(coord i).sub hf,by rw [miss,hx],fun y hy ↦ sub_le_sub_left (hg y hy) _⟩

end Pencil

end PMix.Fixed
