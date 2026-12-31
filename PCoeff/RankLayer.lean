module

public import PCoeff.RankCost

/-! # Disjoint translates in one stack -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}

open Prism.Hinge.Rank
variable {P Q : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}

variable {δ : Fin n → ℝ} {G : Fin n → Set ℝ} {B L : ℝ}


def layer (σ : Equiv.Perm (Fin n)) (δ : Fin n → ℝ) (G : Fin n → Set ℝ)
    (i : Fin n) (l : ℕ) :=
  (fun t ↦ t - cost σ δ i l) ⁻¹' G (σ^[l] i)

theorem Wandering.apart (h : Wandering σ δ G) (i : Fin n) (hl : l < m) :
    Disjoint (layer σ δ G i l) (layer σ δ G i m) := by
  rw [Set.disjoint_left]
  intro t ht hm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hl)
  change t-cost σ δ i (l+1+j) ∈ G (σ^[l+1+j] i) at hm
  rw [show l+1+j = l+(j+1) by omega,cost_add,sub_add_eq_sub_sub] at hm
  rw [add_comm l,Function.iterate_add_apply] at hm
  exact h _ _ ht j hm

theorem layer_vol (σ : Equiv.Perm (Fin n)) (δ : Fin n → ℝ) (G : Fin n → Set ℝ) (i l) :
    volume.real (layer σ δ G i l) = volume.real (G (σ^[l] i)) := by
  unfold layer
  simp only [sub_eq_add_neg,measureReal_def,measure_preimage_add_right]

end RankBand

end PMix.Fixed
