module

public import PCoeff.AxisBend

/-! # The total prefix difference of homologous words -/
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


theorem prefix_gap (hp : p.Valid) (hr : p.bottom = p.top.reverse)
    (hv : Suspend.height p (vector V - vector U) = 0) :
    2 * ((∑ i, position p.top (vector V) i) - ∑ i, position p.top (vector U) i) =
      ((k:ℝ)-1) * ((V.length:ℝ)-U.length) := by
  have hs := Finset.sum_congr (show (Finset.univ : Finset (Fin k)) = Finset.univ from rfl)
    (fun i _ ↦ Reflected.step hp hr hv i)
  have he (i : Fin k) :
      position p.top (vector V - vector U) i =
      position p.top (vector V) i - position p.top (vector U) i :=
    (readFlag p.top i).map_sub _ _
  simp only [he,Pi.sub_apply,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Prism.Hinge.Ink.total,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  linarith only [hs]

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
