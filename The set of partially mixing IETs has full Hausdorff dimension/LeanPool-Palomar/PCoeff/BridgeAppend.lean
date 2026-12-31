module

public import PCoeff.LoftIdentity
public import PCoeff.LoftBoth

/-! # The bilinear concatenation formula for signed word counts -/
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


theorem skew_append (p : Rows (Fin k)) (U V : List (Fin k)) :
    skewSum p (U++V) = skewSum p U + skewSum p V + p.jump (vector V) ⬝ᵥ vector U := by
  induction U with
  | nil => simp [skewSum,vector,dotProduct,Rauzy.visits]
  | cons i U ih =>
    have he : p.jump (vector (U ++ V)) = p.jump (vector U) + p.jump (vector V) := by
      rw [← neg_inj, neg_add,← height_jump,← height_jump,← height_jump]
      rw [append_vector]
      exact map_add (row p) _ _
    rw [List.cons_append,skewSum,ih,he,Pi.add_apply,skewSum,cons_vector,dotProduct_add,
      Traverse.Region.vector_one,dotProduct_single,mul_one]
    ring

theorem same_word (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (ha : follows p x U a b) (hb : follows p x V a c) (hh : U.length = V.length) :
    U = V := by
  obtain ⟨W,rfl,_⟩ := follow_prefix hp hx ha hb hh.le
  simp at hh
  simp [hh]

end Loft
end Relay
end RankBand
end PMix.Fixed
