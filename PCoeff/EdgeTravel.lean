module

public import PCoeff.EdgeCapped

/-! # Telescoping the clipped widths along an arbitrary walk -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Edge
open PMix.Rauzy Suspend PMix.Fixed.Clock Matrix Finset
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z τ : Fin k → ℝ} {a b t : ℝ} {i j : Fin k} {G : Set ℝ}



variable {s c d : ℝ} {v : Fin k → ℝ}


theorem travel (h : Walk p l q) (hp : p.Valid) (hw : Widths l x y)
    (hz : product ℝ l *ᵥ z ∈ cone p) (v : Fin k → ℝ) {u : Fin k → ℝ}
    (hc : Capped l y z s u) :
    |value p x (product ℝ l *ᵥ z) (product ℝ l *ᵥ v) s - value q y z v s| ≤
      u ⬝ᵥ gap s y - u ⬝ᵥ gap s x := by
  induction h generalizing x with
  | nil => rw [hw.2]; simp [product]
  | @cons p r q e l he h ih =>
    obtain ⟨m,hm,hw⟩ := hw
    have hh : Capped l y z s u := by
      intro w h' i
      exact hc w (h'.trans ⟨[e],rfl⟩) i
    rw [show product ℝ (e::l) = e.matrix ℝ * product ℝ l by rfl,← mulVec_mulVec] at hz
    have hi := ih (he.valid hp) hw (cone_step (signed he hp _) hz) hh
    have hl := hc l ⟨[e],rfl⟩ e.winner
    rw [← (h.width_iff.mp hw).2] at hl
    have hj := priced_change he hp hm hz (product ℝ l *ᵥ v) s hl
    rw [show product ℝ (e::l) = e.matrix ℝ * product ℝ l by rfl,← mulVec_mulVec,← mulVec_mulVec]
    exact (abs_sub_le _ _ _).trans ((add_le_add hj hi).trans_eq (by ring))

end Edge
end PMix.Fixed
