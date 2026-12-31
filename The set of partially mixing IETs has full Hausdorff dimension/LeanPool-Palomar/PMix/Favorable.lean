module

public import PMix.RoofMarker
public import PMix.SectorOrder

/-! # Markers imposing the geometry of a single crossing -/
@[expose] public section
noncomputable section
namespace PMix.Reversal
open Matrix PMix.Rauzy
open scoped Matrix

variable {n : ℕ}

structure Favorable (M : Marking n) : Prop where
  rise : ∀ r : Fin (n+1) → ℝ, (∀ i, 0 < r i) →
    ∃ a D, Vertices (r ᵥ* product ℝ M.A) a ∧ Roof.Room (n+1) a D
  order : ∀ x : Fin (n+1) → ℝ, (∀ i, 0 < x i) →
    ∀ i j, i < j → j < Fin.last n → (product ℝ M.B *ᵥ x) j < (product ℝ M.B *ᵥ x) i

theorem favorable (hn : 0 < n) (he : Even (n+1)) :
    ∃ M : Marking n, Favorable M := by
  obtain ⟨K,hK,h⟩ := Roof.ratio n
  obtain ⟨m,hm⟩ := exists_nat_gt (80 * (n+1 : ℝ) * K)
  obtain ⟨M,w,hw,hA,hB⟩ := Roof.with_suffix hn (Roof.walk hn m)
  refine ⟨M,⟨?_,?_⟩⟩
  · intro r hr
    have h' := Roof.pull hw.positiveColumns hr
    rw [hA,product_append,product_append,← vecMul_vecMul,← vecMul_vecMul]
    exact Roof.room _ hn he hK m hm (Roof.pull (walk_positiveLoop n).positiveColumns h') (h _ h')
  · rw [hB]
    exact fun _ hx _ _ hh hj ↦ Width.order hx hh hj

end PMix.Reversal
