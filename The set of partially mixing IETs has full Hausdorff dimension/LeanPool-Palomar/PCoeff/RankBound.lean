module

public import PCoeff.RankNoReturn
public import PCoeff.RankMeas
public import PCoeff.RankPay

/-! # Total head length for a prescribed visit vector -/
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


theorem Board.cover (D : Board p x f n d) (A : Set ℝ)
    (hi : ∀ a ∈ A, Function.Injective (fun l : ℕ ↦ (p.iet x)^[l] a)) :
    volume.real A ≤ ∑ j, volume.real (D.fibre A j) := by
  have he : A = ⋃ j, D.sectionAt A j := by
    refine Set.Subset.antisymm ?_ (Set.iUnion_subset fun j ↦ Set.inter_subset_left)
    intro a ha
    obtain ⟨j,hj⟩ := D.complete a (hi a ha)
    exact Set.mem_iUnion.mpr ⟨j,ha,hj⟩
  have hh := measureReal_iUnion_fintype_le (μ:=volume) (D.sectionAt A)
  rw [← he] at hh
  simpa only [Board.fibre,measureReal_def,measure_preimage_add_right] using hh

theorem head_bound (hp : p.Valid) (hx : ∀ i, 0 < x i) (hd : 0 < d)
    (ha : A ⊆ Head p x f n d) (hm : MeasurableSet A)
    (hi : ∀ a ∈ A, Function.Injective (fun l : ℕ ↦ (p.iet x)^[l] a))
    (hb : A ⊆ Icc 0 B) : volume.real A ≤ d := by
  rcases A.eq_empty_or_nonempty with rfl|⟨a,ha'⟩
  · simpa using hd.le
  obtain ⟨D⟩ := board hp hx hd (ha ha').1 (hi _ ha')
  have h₁ : 0 ≤ ∑ j, |D.basePt j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  have h₂ : 0 ≤ B := (hb ha').1.trans (hb ha').2
  exact (D.cover A hi).trans (((D.wandering hp hx hd ha hi).bound D.nonneg
    (D.fibre_meas hm) (D.fibre_bdd hb) (by linarith)).trans_eq D.total)

end RankBand

end PMix.Fixed
