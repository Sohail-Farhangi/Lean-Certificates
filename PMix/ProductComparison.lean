module

public import PMix.ChainGap
public import PMix.GraphScheme

/-! # It remains to compare the non-product mass to the attainable diagonal mass -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window MeasureTheory Filter
open scoped ENNReal
namespace PMix.Reversal

def ProductComparison (T : ℝ → ℝ) : Prop :=
  ∀ ρ : CouplingSpace, GraphLimit T ρ →
    ∃ r, AttainsNear T r ∧ ENNReal.ofReal (1-r) • μ.prod μ ≤ (ρ : Measure (ℝ × ℝ))

variable {n : ℕ} {x : Row (n+2)}

theorem regular_gap (hx : x ∈ regularParameters n) :
    ∃ z < (1:ℝ), ∀ r : ℝ, AttainsNear (exchange (evenOrder n) x) r → r ≤ z := by
  obtain ⟨_,_,_,_,_,_,_,⟨P⟩⟩ := chain_exists hx
  exact P.attain_gap

theorem regular_data (hx : x ∈ regularParameters n)
    (hc : ProductComparison (exchange (evenOrder n) x)) :
    AlignmentData (exchange (evenOrder n) x) := by
  obtain ⟨z,hz,ha⟩ := regular_gap hx
  refine AlignmentData.of_graph (exchange_preserves _ (regular_normalized hx))
    (regular_attains hx) ⟨z,hz,?_⟩
  intro ρ hρ
  obtain ⟨r,hr,hc'⟩ := hc ρ hρ
  exact ⟨r,ha _ hr,hr,hc'⟩

theorem theoremA_of_product
    (hc : ∀ n : ℕ, 2 ≤ n → Even n → ∀ x ∈ regularParameters n,
      ProductComparison (exchange (evenOrder n) x)) : TheoremA :=
  theoremA_of_regular fun n hn he x hx ↦ regular_data hx (hc n hn he x hx)

end PMix.Reversal
