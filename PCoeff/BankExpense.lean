module

public import PCoeff.BankCredit

/-! # The winner's reserve decreases by the cost of one narrow loss -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Traverse
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock Matrix
open scoped Matrix Classical
variable {k n m : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {i j o w : Fin k}
  {x y z f τ : Fin k → ℝ} {A B U : List (Fin k)}
  {a b c d s t u : ℝ} {G F : Set ℝ}

namespace Bank
open Prism Region
variable {D T K E R : ℝ} {h g : Fin k → ℝ}


theorem credit_spent (he : Step p e q) (hp : p.Valid)
    (hx : WidthStep e x y) (hg : g = h ᵥ* e.matrix ℝ)
    (hw : D < y e.winner) (hl : x e.loser ≤ D) :
    credit D p x h e.winner = credit D q y g e.winner + x e.loser * h e.winner := by
  obtain ⟨U,hu,h₁,h₂⟩ := faces he
  have hy := (he.width_iff.mp hx).1
  have hw' : D < x e.winner := by rw [hx.2.2.1] at hw; exact hw.trans_le (sub_le_self _ (hx.1 _).le)
  have ha : ∀ j ∈ U, x j = y j :=
    fun j hj ↦ (hx.2.2.2 j (fun h' ↦ hu (h' ▸ hj))).symm
  have hb := hx.2.2.2 _ he.1.symm
  have hc : thin D y (e.loser::U) ↔ thin D x U := by
    constructor
    · exact fun hn j hj ↦ by rw [ha _ hj]; exact hn j (List.mem_cons_of_mem _ hj)
    intro hn j hj
    rcases List.mem_cons.mp hj with rfl|hj
    · rwa [hb]
    rw [← ha j hj]; exact hn j hj

  have hh : g e.winner = h e.winner := by rw [hg,Pairs.apply_row,Pairs.move,ite_eq_right he.1]
  rw [credit_suffix h₁ hp hx.1 hw' h,credit_suffix h₂ (he.valid hp) hy hw g,hh]
  by_cases hs : thin D x U
  · rw [ite_eq_left (thin_last.mpr ⟨hs,hl⟩),ite_eq_left (hc.mpr hs),hx.2.2.1]
    ring
  have hn : ¬ thin D y U := by
    intro hh
    exact hs (fun j hj ↦ by rw [ha _ hj]; exact hh j hj)
  rw [ite_eq_right (fun h' ↦ hs (thin_last.mp h').1),ite_eq_right (mt hc.mp hs),
    tail_add hl,tail_congr ha,show e.loser::U = [e.loser]++U from rfl,tail_stop hn]
  ring

end Bank

end Traverse
end PMix.Fixed
