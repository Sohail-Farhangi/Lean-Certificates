module

public import PCoeff.BankExpense
public import PCoeff.BankRefill

/-! # Simultaneous global and endpoint budgets -/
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


def Covered (D T : ℝ) (p : Rows (Fin k)) (x h : Fin k → ℝ) (R : ℝ) :=
  R ≤ cap k D T ∧ ∀ i j, Ends p i j → D < x i → R ≤ credit D p x h i

theorem no_cost (p : Rows (Fin k)) (hd : 0 < D) (ht : 0 < T)
    (hx : ∀ i, 0 < x i) (hs : Safe D T x h) (hr : R ≤ 0) :
    Covered D T p x h R :=
  ⟨hr.trans (by unfold cap; positivity),
    fun _ _ _ hw ↦ hr.trans (credit_ge p hx hs hw)⟩

theorem began (he : Step p e q) (hl : x e.loser ≤ D)
    (h₀ : R ≤ cap k D T) (h₁ : D < x e.winner → R ≤ credit D p x h e.winner) :
    Covered D T p x h R := by
  refine ⟨h₀,?_⟩
  intro i j hj hi
  rcases hj.eq_or_swap he.ends with h|h
  · rw [h.1]
    exact h₁ (h.1 ▸ hi)
  exact ((h.1 ▸ hi : D < x e.loser).not_ge hl).elim

theorem pay_narrow (he : Step p e q) (hx : WidthStep e x y)
    (hg : g = h ᵥ* e.matrix ℝ) (hw : x e.winner ≤ D)
    (hR : Covered D T q y g R) :
    Covered D T p x h (R - (purse D T y g - purse D T x h)) := by
  rw [narrow he.1 hx hg hw,sub_self,sub_zero]
  exact began he (hx.2.1.le.trans hw) hR.1 (fun h ↦ (h.not_ge hw).elim)

end Bank

end Traverse
end PMix.Fixed
