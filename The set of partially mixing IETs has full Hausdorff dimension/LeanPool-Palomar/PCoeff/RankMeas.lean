module

public import PCoeff.RankRoute
public import PCoeff.RowPreserves

/-! # Measurability of the rank fibres -/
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

variable {D : Board p x f n d} {A : Set ℝ}


theorem rank_meas (h : Measurable T) (n : ℕ) :
    Measurable (fun a ↦ rank T n a a) := by
  apply Finset.measurable_fun_sum
  intro j _
  exact Measurable.ite (measurableSet_lt (h.iterate j) measurable_id)
    measurable_const measurable_const

theorem Board.fibre_meas (D : Board p x f n d) (ha : MeasurableSet A) (j : Fin n) :
    MeasurableSet (D.fibre A j) :=
  (ha.inter (measurableSet_eq_fun (rank_meas (Order.measurable_iet p x) n)
    measurable_const)).preimage (measurable_id.add_const _)

theorem Board.fibre_bdd (D : Board p x f n d) (ha : A ⊆ Icc 0 B) (j : Fin n) :
    D.fibre A j ⊆ Icc (-(∑ i, |D.basePt i|)) (B + ∑ i, |D.basePt i|) := by
  intro t ht
  obtain ⟨hl,hr⟩ := ha (show t+D.basePt j ∈ A from ht.1)
  have hi : |D.basePt j| ≤ ∑ i, |D.basePt i| :=
    Finset.single_le_sum (fun i _ ↦ abs_nonneg (D.basePt i)) (Finset.mem_univ j)
  obtain ⟨h₁,h₂⟩ := abs_le.mp hi
  constructor <;> linarith

end RankBand

end PMix.Fixed
