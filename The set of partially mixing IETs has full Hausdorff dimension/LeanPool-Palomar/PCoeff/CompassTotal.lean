module

public import PCoeff.CompassSingle
public import PCoeff.CompassTransport

/-! # Summing the branch inequalities through a full reversal -/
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

open scoped Classical
variable {P Q : Span} {D E R : Finset Span}


variable {hx : ∀ i, 0 < x i}

def centers (p : Rows (Fin k)) (x : Fin k → ℝ) (D : Finset Span) :=
  ∑ i, layers D ((position p.top x i+(position p.top x i + x i))/2)

structure Woven (p : Rows (Fin k)) (x : Fin k → ℝ) (hx : ∀ i, 0 < x i) (L : ℝ)
    (D E : Finset Span) : Prop where
  full : ∀ P ∈ D, frame P L
  cut : ∀ P ∈ D, ∀ Q ∈ E, ∀ i, Wall P Q L (branch p x hx i)
  tie : ∀ i, Align (branch p x hx i) (p.jump x i) D E

theorem Woven.total (hw : Woven p x hx L D E)
    (hp : p.Valid) (hl : L = ∑ i, x i)
    (hr : ∀ i, (branch p x hx i).lo + (branch p x hx i).hi = L - p.jump x i) :
    centers p x D ≤ payout p x L D E := by
  have hb (i) := payout_high (one p x i) (hr i) D
  have hv := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ hb i)
  rw [Finset.sum_congr rfl (fun i _ ↦ aligned (hr i) (hw.tie i) p x)] at hv
  refine hv.trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun Q hQ ↦ clip_single hp hx hl (hw.full P hP) (hw.cut P hP Q hQ)

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
