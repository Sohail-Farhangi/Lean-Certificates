module

public import PCoeff.LayerRanks

/-! # Reconstructing a word from ordered orbit points -/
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


theorem path (h : March (p.iet x) R d) (ha : ∀ i, R i ∈ piece p.top x (D i)) :
    follows p x (List.ofFn D) (R 0) (R 0 - d) := by
  suffices ∀ (c : ℝ), p.iet x (R (Fin.last n)) = c →
      follows p x (List.ofFn D) (R 0) c from this _ h.2
  have hs := h.1
  clear h
  intro c hc
  induction n with
  | zero =>
    rw [List.ofFn_succ,follows]
    exact ⟨ha _,by simpa [follows] using hc⟩
  | succ n ih =>
    rw [List.ofFn_succ,follows]
    refine ⟨ha _,?_⟩
    have he : p.iet x (R 0) = R (Fin.succ 0) := hs 0
    rw [he]
    exact ih (R:=fun i ↦ R i.succ) (D:=fun i ↦ D i.succ) (fun i ↦ ha i.succ)
      (fun i ↦ hs i.succ) hc

theorem permute_word (σ : Equiv.Perm (Fin (n+1))) :
    vector (List.ofFn (D ∘ σ)) = vector (List.ofFn D) := by
  funext i
  have ht := Equiv.sum_comp σ (fun j ↦ (Pi.single i (1:ℝ) : Fin k → ℝ) (D j))
  have he (v : Fin k → ℝ) : (Pi.single i 1) ⬝ᵥ v = v i := by rw [single_dotProduct,one_mul]
  rw [← he (vector (List.ofFn (D ∘ σ))),← he (vector (List.ofFn D)),tally_eq,tally_eq,List.map_ofFn,List.map_ofFn,
    List.sum_ofFn,List.sum_ofFn]
  exact ht

end Rank

end Hinge

end Prism
end PMix.Fixed
