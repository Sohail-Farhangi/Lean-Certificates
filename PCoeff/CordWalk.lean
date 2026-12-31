module

public import PCoeff.CordRate

/-! # The discrepancy decreases at a crossing, including on the final step -/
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

variable {v : Fin k → ℝ}

namespace Thread
variable {e : Arrow (Fin k)} {C D : Fin k → List Bool} {y : Fin k → ℝ} {σ : Side}

open Rank
variable {α : Type} [Fintype α] {Y Z : α → ℝ} {F' : α → Fin k} {K : Fin k → List α} {m n : ℕ}

variable {P : Fin (n+1) → ℝ} {L : Fin (m+1) → ℝ} {I : Fin (n+1) → Fin k} {J : Fin (m+1) → Fin k}

variable {T : ℝ → ℝ}

variable {X : Fin k → ℝ} {M N : List (Arrow (Fin k))}

variable {f g : α → ℝ} {φ : ℝ → ℝ} {D' : Finset α} {u : ℝ}


def Drops (L : Fin (m+1) → ℝ) (b : ℝ) (φ : ℝ → ℝ) (T : ℝ → ℝ) :=
  ∀ j, φ (T (L j)) = φ (L j) - if T (L j) ∈ Ico (L 0-b) (L 0) then 1 else 0

theorem Drops.dec (h : Drops L b φ T) (hL : March T L b) : Antitone (φ ∘ L) := by
  suffices H : Monotone (fun i ↦ -φ (L i)) from fun _ _ h ↦ neg_le_neg_iff.mp (H h)
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  have hh := h i.castSucc
  rw [hL.1] at hh
  rw [hh]
  split <;> linarith

theorem Drops.finish (h : Drops L b φ T) (hL : March T L b) (hb : 0 < b) :
    ∀ i, φ (L 0-b) < φ (L i) := by
  have hh := h (Fin.last m)
  rw [hL.2,ite_eq_left (show L 0-b ∈ Ico (L 0-b) (L 0) from ⟨le_rfl,sub_lt_self _ hb⟩)] at hh
  intro i
  exact (hh.trans_lt (sub_lt_self _ one_pos)).trans_le (h.dec hL (Fin.le_last i))

theorem Drops.misses (h : Drops L b φ T) (hL : March T L b) (hb : 0 < b) (i) :
    L i ≠ L 0-b := fun he ↦ (h.finish hL hb i).ne (congrArg φ he.symm)

end Thread

end Hinge

end Prism
end PMix.Fixed
