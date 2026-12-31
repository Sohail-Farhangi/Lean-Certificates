module

public import PCoeff.AxisFees
public import PCoeff.AxisPrefix

/-! # Summing the start-inclusive ranks at the branch centers -/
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


theorem Ledger.centers_eq (h : Ledger (p.iet x) L c P U.length V.length R)
    (ht : ∀ i, hub p x i ∈ Ioc 0 L) (ha : ∀ i, Avoid (insert P R) (hub p x i))
    (hp : P ∉ R) :
    centers p x (insert P R) = k*c + (bend p x V P.lo - bend p x U P.hi) +
      ((∑ i, position p.top (vector V) i) - ∑ i, position p.top (vector U) i) := by
  change ∑ i, layers (insert P R) (hub p x i) = _
  rw [Finset.sum_congr rfl (fun i _ ↦ h.with_start (ht i) (ha i) hp)]
  simp only [bend,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
