module

public import PCoeff.TwinAbundant

/-! # The solitary stationary limit suffices for Theorem C -/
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


open Peak

theorem abundant_of_not_solitary {π : Equiv.Perm (Fin k)} (S : Shining π)
    (hk : 4 ≤ k) (h : ¬ Solitary S.row) : Abundant S := by
  unfold Solitary Simple at h
  push Not at h
  obtain ⟨p,hp,i,j,he,hn⟩ := h
  exact twin_abundant S hk hp (i:=i) (j:=j) ⟨hn,he⟩

def SolitaryLimits := ∀ k, 4 ≤ k → ∀ (π : Equiv.Perm (Fin k)) (S : Shining π),
  Solitary S.row → Regular S

theorem theoremC_of_solitary (h : SolitaryLimits) : TheoremC := by
  apply theoremC_of_stationary
  intro k hk
  obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2,by omega⟩
  obtain ⟨S,hS⟩ := reverse_chart hk
  refine ⟨⟨S,hS,h _ hk _ S hS⟩,fun π T ↦ ?_⟩
  by_cases ht : Solitary T.row
  · exact Or.inl ⟨ht,h _ hk _ T ht⟩
  exact Or.inr (abundant_of_not_solitary T hk ht)

end Prism
end PMix.Fixed
