module

public import PCoeff.LayerRanks

/-! # The net displacement of a selected layer -/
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

namespace Rank
open Finset
variable {m n : ℕ} {f g h u y : Fin n → ℝ} {A' B' : Fin n → Fin k}

variable {T : ℝ → ℝ} {P Q R : Fin (n+1) → ℝ}

variable {X Y : Fin k → ℝ}

variable {N : ℕ} {L : Fin (N+1) → ℝ} {D : Fin (n+1) → Fin k} {E : Fin (N+1) → Fin k}

variable {φ : Fin (N+1) ≃ Fin (n+1) × Fin m}


theorem March.sum (h : March T P d) : ∑ i, T (P i) = ∑ i, P i - d := by
  rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ P,h.2]
  simp_rw [h.1]
  ring

theorem last_step (hP : ∑ i, T (P i) = ∑ i, P i - d)
    (he : ∀ i, T (R i) - T (P i) = R i - P i)
    (hs : ∀ i : Fin n, T (R i.castSucc) = R i.succ) : March T R d := by
  refine ⟨hs,?_⟩
  have hh := Finset.sum_congr (s₁:=univ) rfl (fun i _ ↦ he i)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,hP,Fin.sum_univ_castSucc,
    Fin.sum_univ_succ R] at hh
  simp_rw [hs] at hh
  linarith only [hh]

end Rank

end Hinge

end Prism
end PMix.Fixed
