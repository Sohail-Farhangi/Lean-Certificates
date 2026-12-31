module

public import PCoeff.MeshSteps

/-! # The half-open dyadic partition, including the two endpoints -/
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


theorem point_first (hu : u ∈ Ioo (0:ℝ) 1) (hb : u < b) (ht : b ≤ 1) :
    ∃ n ∈ Finset.range (steps u+1), b ∈ Ioc (point u n) (2*point u n) := by
  have h (N : ℕ) : b ≤ 2*point u N →
      ∃ n ∈ Finset.range (N+1), b ∈ Ioc (point u n) (2*point u n) := by
    induction N with
    | zero => exact fun hv ↦ ⟨0,by simp,by simpa [point] using hb,hv⟩
    | succ N ih =>
      intro hh
      by_cases hh' : b ≤ 2 * point u N
      · obtain ⟨n,hn,hv⟩ := ih hh'
        exact ⟨n,Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hn)),hv⟩
      exact ⟨N+1,Finset.mem_range.mpr (Nat.lt_succ_self _),
        by rw [point,pow_succ',← mul_assoc,mul_comm u, mul_assoc]; exact lt_of_not_ge hh',hh⟩
  exact h _ (ht.trans (span_last hu).2.le)

def crop (i : Fin k) (a : ℝ) (Y : Set ((Fin k → ℝ) × (Fin k → ℝ))) :=
  Y ∩ {y | y.1 i ∈ Ioc a (2*a)}

theorem crop_apart (i : Fin k) (Y : Set ((Fin k → ℝ) × (Fin k → ℝ)))
    (hu : 0 < u) {m n : ℕ} (hn : m ≠ n) :
    Disjoint (crop i (point u m) Y) (crop i (point u n) Y) := by
  refine Set.disjoint_left.mpr fun y hy hy' ↦ ?_
  rcases lt_or_gt_of_ne hn with h|h
  · exact hy'.2.1.not_ge (hy.2.2.trans (point_le _ _ h hu))
  exact hy.2.1.not_ge (hy'.2.2.trans (point_le _ _ h hu))

end Strand

end Hinge

end Prism
end PMix.Fixed
