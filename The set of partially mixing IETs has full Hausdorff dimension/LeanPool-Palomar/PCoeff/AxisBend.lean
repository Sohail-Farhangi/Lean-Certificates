module

public import PCoeff.AxisDual

/-! # Extracting the branch-center term letter by letter -/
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


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}

namespace PrismPair
variable {L J : ℝ}


def bend (p : Rows (Fin k)) (x : Fin k → ℝ) (U : List (Fin k)) (a : ℝ) :=
  ∑ i, (rank (p.iet x) U.length a (hub p x i) - position p.top (vector U) i)

theorem bend_cons (hp : p.Valid) (hx : ∀ i, 0 < x i) (hr : p.bottom = p.top.reverse)
    (hl : L = ∑ i, x i) (ha : a ∈ piece p.top x i) (U : List (Fin k)) :
    bend p x (i::U) a = probe (L-a) (p.iet x a) + bend p x U (p.iet x a) := by
  have ht (j : Fin k) : probe (hub p x j) a = position p.top (vector [i]) j +
      (if i = j then probe (L-a) (p.iet x a) else 0) := by
    have he := branch_probe hp.1 (fun j ↦ (hp.2.2 j).1) hx ha (i:=j) (u:=x j/2)
      ⟨by linarith [hx j],by linarith [hx j]⟩
    rw [show hub p x j = position p.top x j+x j/2 by unfold hub; ring,he]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl,ite_eq_left rfl,probe,probe]
      have hd := dual_step hp hx hr hl ha
      unfold hub at hd
      split_ifs <;> first | rfl | linarith
    rw [ite_eq_right hij,ite_eq_right hij]
  have h (j : Fin k) :
      rank (p.iet x) (i::U).length a (hub p x j) - position p.top (vector (i::U)) j =
      (if i = j then probe (L-a) (p.iet x a) else 0) +
      (rank (p.iet x) U.length (p.iet x a) (hub p x j) - position p.top (vector U) j) := by
    rw [List.length_cons,rank_succ,ht,cons_vector i U,position_add]
    ring
  rw [bend,Finset.sum_congr rfl (fun j _ ↦ h j),Finset.sum_add_distrib]
  simp [bend]

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
