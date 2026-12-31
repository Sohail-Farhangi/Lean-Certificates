module

public import PMix.ZipTopKeep
public import PMix.ZipBottomKeep

/-! # A Rauzy move preserves the zipper chart -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors Set
open scoped Matrix

variable {α X : Type*} [DecidableEq α] {H : Motion X} {P : ℝ → ℝ → X} {d : ℝ}
    {p q : Rows α} {x y a b : α → ℝ} {e : Arrow α}


variable [Fintype α]

theorem Chart.step (C : Chart H P d p x a) (ht : Step p e q)
    (hp : p.Valid) (hx : WidthStep e x y) (ha : Subtract e a b) (hd : d ≤ y e.winner) :
    Chart H P d q y b := by
  have hw := table (ht.cuts hp hx) hx.2.2
  have hz := table (ht.signed_cuts hp ha) ha
  have hy := ((ht.width_iff.mp hx).1 e.winner)
  cases hs : e.side with
  | top =>
    rw [hs] at hw hz
    exact TopStep.keep ⟨hw,hz,ht.1,hx.1 e.loser,hy,hd⟩ C
  | bottom =>
    rw [hs] at hw hz
    exact BottomStep.keep ⟨hw,hz,ht.1,hx.1 e.loser,hy,hd⟩ C

end PMix.Zip
