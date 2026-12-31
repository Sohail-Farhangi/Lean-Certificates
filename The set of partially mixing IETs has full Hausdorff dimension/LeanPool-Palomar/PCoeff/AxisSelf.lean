module

public import PCoeff.AxisForeign

/-! # The sum of the self ranks at the two ends of a word -/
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


theorem probe_ne (hn : a ≠ b) : probe a b + probe b a = 1 := by
  rcases hn.lt_or_gt with h|h <;> simp [probe,h,h.not_gt]

theorem weak_total (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hi : Function.Injective (fun i : ℕ ↦ (p.iet x)^[i] a))
    (hf : follows p x U a b) (hn : 0 < U.length) :
    weak (p.iet x) U.length a b + rank (p.iet x) U.length a a =
      (U.length:ℝ) - skewSum p U := by
  have he := ending hf
  have hne : a ≠ b := fun h ↦ hn.ne (hi (h.trans he.symm))
  have ht := skew_stat hp hx hi hf
  rw [arrivals he,coreRank,show probe a a = 0 by simp [probe]] at ht
  rw [weak_self hi he hn,arrivals he,coreRank,show probe b b = 0 by simp [probe]]
  linarith only [ht,probe_ne hne]

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
