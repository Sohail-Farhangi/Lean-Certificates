module

public import PCoeff.LineageOrder

/-! # Choosing the leftmost label in the return order -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Lineage


open PMix.Rauzy PMix.Wedge
namespace Docket
variable {n : ℕ} (R₀ : Docket n)

theorem head_exists : ∃ i, ∃ u, R₀.row.top = i :: u := by
  obtain ⟨_,a,b,A,B,_,ht,_⟩ := R₀.standard
  exact ⟨a,_,ht⟩

def first := R₀.head_exists.choose
theorem first_piece (x : Row (n+2)) :
    piece R₀.row.top x R₀.first = Ico 0 (x R₀.first) := by
  obtain ⟨u,hu⟩ := R₀.head_exists.choose_spec
  change R₀.row.top = R₀.first :: u at hu
  simp [piece,hu,position]

end Docket

end PMix.Lineage
