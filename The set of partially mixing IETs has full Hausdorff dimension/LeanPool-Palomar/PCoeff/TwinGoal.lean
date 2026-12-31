module

public import PCoeff.HingeAll
public import PCoeff.TwinReverse
public import PCoeff.HingeMinimum
public import PCoeff.HingeLower
public import PCoeff.SolitaryGoal

/-! # Sufficiency of convergence for the symmetric charts -/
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


open Hinge Peak

def TwinConvergence := ∀ k, 4 ≤ k → ∀ (π : Equiv.Perm (Fin k)) (S : Shining π),
  Peak.Symmetric S → Solitary S.row → ∃ κ, Tendsto (hitRatio S) (𝓝[>] 0) (𝓝 κ)

theorem theoremC_of_twin (h : TwinConvergence) : TheoremC := by
  intro k hk
  obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2,by omega⟩
  have reg (π : Equiv.Perm (Fin (n+2))) (S : Shining π) (he : Peak.Symmetric S)
      (hs : Solitary S.row) : First S := by
    obtain ⟨κ,hκ⟩ := h _ hk π S he hs
    obtain ⟨c,hc,hh⟩ := substantial S hk
    exact ⟨hs,κ,hc.trans_le (ge_of_tendsto hκ hh),hκ⟩
  obtain ⟨T,hs,ht⟩ := twin_reverse hk
  obtain ⟨c,hc,_,hD⟩ := first T hk (reg _ T ht hs)
  choose G hg using fun i : Peak.Index (n+2) ↦ symmetric_exists hk i.property
  apply select hk (fun i ↦ chartSection (G i)) (fun i ↦ (G i).toMark.orders)
    (fun i ↦ (G i).earlier) (fun i ↦ (G i).upper)
  intro i
  by_cases hx : Solitary (G i).row
  · exact first _ hk (reg _ _ (hg i) hx)
  exact ⟨c,omitted _ hk (abundant_of_not_solitary (G i) hk hx) hc hD⟩

end Prism
end PMix.Fixed
