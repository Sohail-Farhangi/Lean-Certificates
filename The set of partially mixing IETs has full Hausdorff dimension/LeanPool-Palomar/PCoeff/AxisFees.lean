module

public import PCoeff.AxisLedger

/-! # Ranks on adjoining the interval between the two starts -/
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


theorem Ledger.with_start (h : Ledger T L c P m n R) (ht : t ∈ Ioc 0 L)
    (ha : Avoid (insert P R) t) (hp : P ∉ R) :
    layers (insert P R) t = c + rank T n P.lo t - rank T m P.hi t := by
  have h₀ : Avoid R t := fun r hr ↦ ha r (Finset.mem_insert_of_mem hr)
  have h₁ := h.at_point ht h₀
  unfold layers at h₁ ⊢
  rw [Finset.sum_insert hp,h₁,layer_term (ha P (Finset.mem_insert_self ..)),coreRank,coreRank]
  ring

theorem pair_at (P Q : Span) (L : ℝ) :
    pairCost L P Q = probe (L-P.lo) Q.lo - probe (L-P.hi) Q.hi := by
  simp only [pairCost,probe,lt_sub_iff_add_lt']

theorem Ledger.row (h : Ledger T L c P m n R) (hl : Q.lo < L) (hh : 0 ≤ Q.hi) :
    ∑ r ∈ R, pairCost L Q r =
    c + coreRank T n P.lo (L-Q.lo) - coreRank T m P.hi (L-Q.hi) := by
  simp_rw [pair_at]
  rw [Finset.sum_sub_distrib,h.low _ (sub_pos.mpr hl),h.high _ (sub_le_self _ hh)]

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
