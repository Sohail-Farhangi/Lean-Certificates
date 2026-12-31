module

public import PCoeff.AxisBend
public import PCoeff.AxisCore

/-! # A signed word count from interior ranks on the reflection axes -/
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


def ends (T : ℝ → ℝ) (L : ℝ) (n : ℕ) (a b : ℝ) :=
  probe (L-a) b + coreRank T n a (L-a) + coreRank T n a (L-b)

theorem skew_axis (hp : p.Valid) (hx : ∀ i, 0 < x i) (hr : p.bottom = p.top.reverse)
    (hl : L = ∑ i, x i) (hf : follows p x U a b) :
    skewSum p U + bend p x U a + coreRank (p.iet x) U.length a (L/2) =
      ends (p.iet x) L U.length a b := by
  induction U generalizing a with
  | nil =>
    have he : a = b := ending hf
    subst b
    have hz : vector ([] : List (Fin k)) = 0 := by ext; simp [vector]
    have hv (i : Fin k) : position p.top 0 i = 0 := (readFlag p.top i).map_zero
    simp only [skewSum,bend,List.length_nil,hz,hv,ends,coreRank,rank,
      Finset.range_zero,Finset.sum_empty,sub_zero,Finset.sum_const_zero,diagonal]
    ring
  | cons i U ih =>
    have hb : (p.iet x)^[U.length] (p.iet x a) = b := ending hf.2
    have h₀ := dual_rank hp hx hr hl hf.1 hf.2
    rw [arrivals hb] at h₀
    have ht := ih hf.2
    rw [ends,probe_flip L (p.iet x a) b] at ht
    simp only [coreRank,diagonal] at ht
    rw [skewSum,bend_cons hp hx hr hl hf.1,ends,List.length_cons,core_succ,core_succ,core_succ]
    rw [coreRank] at h₀
    linarith only [ht,h₀]

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
