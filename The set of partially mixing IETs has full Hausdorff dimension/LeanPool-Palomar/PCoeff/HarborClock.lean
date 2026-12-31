module

public import PCoeff.HarborAbsolute
public import PCoeff.EdgeFinite

/-! # The new integer clock dominates a unit roof -/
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


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

theorem clock (h : Walk p M r) (hp : p.Valid) (ht : Absolute p)
    (hz : ∀ i, height r z i ≤ 1)
    (hf : height r (vector U - f) = 0) :
    ∑ i, (product ℝ M *ᵥ f) i = (time M U : ℝ) ∧
      height r z ⬝ᵥ f ≤ time M U := by
  have he := ht.kills h hp hf
  rw [dotProduct_sub,sub_eq_zero] at he
  constructor
  · rw [time_eq,he,tick,← Matrix.dotProduct_mulVec]
    simp [dotProduct]
  rw [← roof_eq (h.valid hp) hf z]
  refine le_trans ?_ (show (U.length:ℝ) ≤ time M U by exact_mod_cast time_ge M U)
  change Edge.cost (height r z) U ≤ _
  clear he hf
  induction U with
  | nil => simp [Edge.cost,dotProduct,vector,visits]
  | cons i U ih =>
    rw [List.length_cons,Nat.cast_succ,show i::U = [i]++U from rfl,Edge.cost_add,
      Edge.cost_one,add_comm _ (1:ℝ)]
    exact add_le_add (hz i) ih

end Harbor
end RankBand
end PMix.Fixed
