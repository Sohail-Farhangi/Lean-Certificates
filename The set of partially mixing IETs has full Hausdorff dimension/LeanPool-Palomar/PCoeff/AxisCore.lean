module

public import PCoeff.CompassFinal
public import PCoeff.BridgeWords

/-! # The strict rank of interior points with either endpoint omitted -/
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


def coreRank (T : ℝ → ℝ) (n : ℕ) (a t : ℝ) := rank T n a t - probe t a

theorem core_succ (T : ℝ → ℝ) (n : ℕ) (a t : ℝ) :
    coreRank T (n+1) a t = rank T n (T a) t := by
  rw [coreRank,rank_succ,add_sub_cancel_left]

theorem arrivals (he : T^[n] a = b) (t : ℝ) :
    rank T n (T a) t = coreRank T n a t + probe t b := by
  have hh := next_rank (a:=a) (d:=a-b) (he.trans (sub_sub_cancel _ _).symm) t
  rw [band,sub_sub_cancel] at hh
  rw [coreRank,hh]
  ring

theorem diagonal (L a : ℝ) : probe (L-a) a = probe (L/2) a := by
  unfold probe
  split_ifs <;> first | rfl | linarith

theorem probe_flip (L a b : ℝ) : probe (L-a) b = probe (L-b) a := by
  unfold probe
  split_ifs <;> first | rfl | linarith

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
