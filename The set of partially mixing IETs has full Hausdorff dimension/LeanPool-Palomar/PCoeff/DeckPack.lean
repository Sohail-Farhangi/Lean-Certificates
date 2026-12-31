module

public import PCoeff.DeckFixed
public import PCoeff.DeckSample

/-! # Mixed packets and their per-symbol cost -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Deck
open PMix.Tree PMix.Fixed.Pressure PMix.Fixed.Radial.Plant Real
open scoped Classical
variable {α ι η : Type} [Fintype ι] [Fintype η] {n m : ℕ} {G : Gauge α} {C R ρ : ℝ}

structure Pack (G : Gauge α) (C ρ : ℝ) (n : ℕ) (ι η : Type) [Fintype ι] [Fintype η] where
  F : Packet α ι 1
  H : Packet α η n
  pos : 0 < ρ
  lt : ρ < 1
  left : F.Cheap G C
  right : H.Cheap G C

namespace Pack
variable (D : Pack G C ρ n ι η)

def item := Sum.elim D.F.item D.H.item

def law := Boost.mix D.F.law D.H.law D.pos D.lt

theorem price (i : ι ⊕ η) :
    D.law.free i ≤ exp C * G.wt G.b (D.item i).word := by
  cases i with
  | inl i =>
    exact (mul_le_of_le_one_left (D.F.law.pos i).le (sub_le_self 1 D.pos.le)).trans (D.left i).1
  | inr i =>
    exact (mul_le_of_le_one_left (D.H.law.pos i).le D.lt.le).trans (D.right i).1

theorem roof (i : ι ⊕ η) :
    G.roof _ (D.item i).word ≤ C*(D.item i).len := by
  cases i with
  | inl i => exact (D.left i).2
  | inr i => exact (D.right i).2

end Pack

end Deck

end PMix.Fixed
