module

public import PCoeff.ShapeStep
public import PCoeff.ShapeRank

/-! # A coordinate ray at the end of a row has one sign -/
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

namespace Shape
variable {s c : ℝ} {V U : List (Fin k)} {v : Fin k → ℝ}


theorem sign (hp : p.Valid) (ht : p.top = A ++ [w]) (j : Fin k) :
    height p (Pi.single w 1) j = 0 ∨
      height p (Pi.single w 1) j = -1 ∧ position p.bottom (Pi.single w 1) j = 1 := by
  have hn := hp.1
  have hj := (hp.2.2 j).1
  rw [ht] at hn hj
  by_cases h : w = j
  · subst j
    left
    have he := congrFun (congrFun (skew hp) w) w
    rw [transpose_apply,neg_apply,basis_form] at he
    linarith
  have ha := Pairs.before_last hn hj h
  rw [height_eq,Suspend.up,dn,ht,ha,zero_add]
  rcases rank0 hp.2.1 (x:=fun _ ↦ 0) (fun _ ↦ le_rfl) (hp.2.2 w).2 (hp.2.2 j).2 with h'|h'
  · left; rw [h',neg_zero]
  exact Or.inr ⟨by rw [h'.1],h'.1⟩

theorem tip_max (hp : p.Valid) (hx : ∀ j, 0 ≤ x j) (j : Fin k) :
    position p.bottom x j + x j ≤ ∑ i, x i := by
  rw [← spanLen_full hp.2.1 (fun i ↦ (hp.2.2 i).2)]
  exact tip0 (hp.2.2 j).2 hx

end Shape

end Prism
end PMix.Fixed
