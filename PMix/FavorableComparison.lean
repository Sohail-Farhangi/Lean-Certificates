module

public import PMix.FavorableStage
public import PMix.ProductComparison

/-! # The reduction with the new chart constraints in both directions -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window MeasureTheory
open scoped ENNReal
namespace PMix.Reversal

theorem theoremA_of_favorable
    (hc : ∀ n : ℕ, 2 ≤ n → Even n → ∀ U : Atlas n, Favorable U.M →
      ∀ δ, ∀ D : Settings U.family.A, ∀ ω : ℕ → Fin U.L.m,
        Regular D δ U.family.initialHeight ω →
          ProductComparison (exchange (evenOrder n) (U.family.parameter ω))) : TheoremA := by
  apply theoremA_of_even
  intro n hn he
  rw [← full_favorable hn he]
  apply dimH_mono
  intro x hx
  have hm := favorable_subset hx
  have ht := regular_normalized hm
  obtain ⟨U,hU,δ,D,ω,hw,rfl⟩ := hx
  exact ⟨ht,by simp,(regular_data hm (hc _ hn he U hU δ D ω hw)).realize
    (exchange_preserves _ ht)⟩

end PMix.Reversal
