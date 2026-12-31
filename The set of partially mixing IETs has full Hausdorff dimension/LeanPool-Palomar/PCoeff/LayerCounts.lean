module

public import PCoeff.LayerLabels

/-! # Repeating all visit counts gives the required labeling -/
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


def letters (φ : Fin (N+1) ≃ Fin (n+1) × Fin m) (D : Fin (n+1) → Fin k) :=
  fun i ↦ D (φ i).1

theorem repeats (φ : Fin (N+1) ≃ Fin (n+1) × Fin m)
    (hv : vector (List.ofFn E) = (m:ℝ) • vector (List.ofFn D)) :
    Same (letters φ D) E := by
  intro w
  have hh := congrArg (fun v ↦ w ⬝ᵥ v) hv
  simp only [dotProduct_smul,smul_eq_mul,tally_eq,List.map_ofFn,List.sum_ofFn,
    Function.comp_apply] at hh
  rw [hh]
  exact (Equiv.sum_comp φ (fun j ↦ w (D j.1))).trans (by
    rw [Fintype.sum_prod_type]; simp [Finset.mul_sum])

end Rank

end Hinge

end Prism
end PMix.Fixed
