module

public import PCoeff.BridgeAppend

/-! # Signed counts on the two sides of a commuting pair of words -/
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


theorem bridge_vector (h : U ++ W = P ++ V) :
    vector V - vector U = vector W - vector P := by
  have he := congrArg vector h
  rw [append_vector,append_vector] at he
  apply sub_eq_sub_iff_add_eq_add.mpr
  rw [add_comm,← he,add_comm]

theorem skew_bridge (hp : p.Valid) (h : U ++ W = P ++ V)
    (hv : Suspend.height p (vector W - vector P) = 0) :
    skewSum p V - skewSum p U =
      skewSum p W - skewSum p P + 2 * (p.jump (vector W) ⬝ᵥ vector U) := by
  have he := congrArg (skewSum p) h
  rw [skew_append,skew_append] at he
  have h₁ : p.jump (vector V) = p.jump (vector U) :=
    same_jump (by rwa [bridge_vector h])
  have h₂ := Edge.jump_eq hp hv (vector U)
  rw [h₁,← h₂,Arc.dual hp (vector U),height_jump,neg_dotProduct] at he
  linarith only [he]

end Loft
end Relay
end RankBand
end PMix.Fixed
