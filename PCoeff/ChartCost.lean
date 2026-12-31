module

public import PCoeff.TheoremC

/-! # The local leading coefficient in induced coordinates -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed


namespace Prism
open Peak Return Hinge.Strand PMix.Lineage
open scoped Classical
variable {k n : ℕ} {π : Equiv.Perm (Fin k)}

/-- A ratio of the normalized site sum and twice the critical return rate.
This definition does not use a Hausdorff dimension or its asymptotics. -/
def chartCost (S : Shining π) : ℝ :=
  Gate.coefficient S.row S.L S.R / (2 * (chartSection S).gauge.rateCut)

/-- The actual limit, not just its existence, for the symmetric solitary sections. -/
theorem chartLimit (S : Shining π) (hk : 4 ≤ k)
    (ht : Peak.Symmetric S) (hs : Solitary S.row) :
    Tendsto (hitRatio S) (𝓝[>] 0) (𝓝 (Gate.coefficient S.row S.L S.R)) :=
  Gate.pin_limit hk ht hs (fun A ↦ A.full_signal S.standard (by omega) hs)
    (Gate.Bay.Walnut.pins hk ht hs)

theorem chartBudget {ρ : Equiv.Perm (Fin (n+2))} (S : Shining ρ)
    (hk : 4 ≤ n+2) (ht : Peak.Symmetric S) (hs : Solitary S.row) :
    Budget (chartSection S) (chartCost S) := by
  have hκ := chartLimit S hk ht hs
  obtain ⟨c,hc,hh⟩ := substantial S hk
  have hl := lead_of_limit S.cut S.standard _ (Prism.uniform S) (hc.trans_le (ge_of_tendsto hκ hh)) hκ
  obtain ⟨hc',h₁,h₂⟩ := fixed_leading S.cut S.margin S.standard S.clean _ S.bd hk
    (principal_of_geo S.cut S.margin S.standard S.clean _ hl)
  have hi := genuine S hk hs (Mosaic.reach_shining S)
  have h := (chartSection S).lower_loss Set.univ hk hc' hi h₂
  simp only [all_orders] at h
  exact ⟨hc',h₁,h⟩

end Prism
end PMix.Fixed
