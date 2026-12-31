module

public import PCoeff.PrismOrigin

/-! # A flat order must repeat a height function -/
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


theorem escape (hk : 4 ≤ k) (i j a : Fin k) :
    ∃ b, b ≠ i ∧ b ≠ j ∧ b ≠ a := by
  let s : Finset (Fin k) := {i,j,a}
  have hs : s.card ≤ 3 := (Finset.card_insert_le i {j,a}).trans (Nat.succ_le_succ
    ((Finset.card_insert_le j {a}).trans (by simp)))
  by_contra! he
  have ht : s = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro b
    simp only [s,Finset.mem_insert,Finset.mem_singleton]
    exact or_iff_not_imp_left.mpr (fun hi ↦ or_iff_not_imp_left.mpr (he b hi))
  rw [ht,Finset.card_univ,Fintype.card_fin] at hs
  omega

theorem flat_height (h : Axis p o w A A) (hi : i ≠ o) (hi' : i ≠ w) (x : Fin k → ℝ) :
    height p x i = x o - x w := by
  have ha := (h.mem hi hi').1
  rw [height_eq,Suspend.up,dn,h.2.2.1,h.2.2.2,position,position,
    ite_eq_right hi,ite_eq_right hi',position_in _ _ ha,position_in _ _ ha]
  ring

theorem Simple.nonflat (hs : Simple p) (hk : 4 ≤ k) : ¬Flat p := by
  rintro ⟨o,w,A,h⟩
  obtain ⟨i,hi,hi',_⟩ := escape hk o w w
  obtain ⟨j,hj,hj',hne⟩ := escape hk o w i
  exact hne (hs j i (fun x ↦ (flat_height h hj hj' x).trans (flat_height h hi hi' x).symm))

end Prism
end PMix.Fixed
