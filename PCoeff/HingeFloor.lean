module

public import PCoeff.HingeAll
public import PCoeff.HingeSelect
public import PCoeff.HingeThreshold

/-! # Strict deficit at the conjectured scale in all arities -/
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


open PMix.Lineage Peak

theorem floor_all (hk : 4 ≤ k) : FloorBound k := by
  obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2,by omega⟩
  apply floor_select hk (lighted hk) (clans hk) (in_clans hk) (light_covers hk)
  intro i
  let S := bright hk i
  obtain ⟨κ,hκ,hl⟩ := substantial S hk
  exact Return.fixed_loss S.cut S.margin S.standard S.clean _ S.bd hk (uniform S) hκ hl

end Prism
end PMix.Fixed
