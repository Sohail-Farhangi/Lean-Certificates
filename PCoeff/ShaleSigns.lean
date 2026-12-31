module

public import PCoeff.FlintLimit
public import PCoeff.SeaFace

/-! # Transport of the sign condition to all later cuts -/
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

namespace Flint
open Prism Hinge.Strand Matrix
variable {w : Fin k} {A B : List (Fin k)} {g : Fin k → ℝ}

namespace Shale
variable {L : List (Arrow (Fin k))} {D E : ℝ} {H : Fin k → ℝ}


theorem signs (h : Walk p L r) (hp : p.Valid) (hs : Signed p f) :
    Signed r (undo L f) := by
  induction h generalizing f with
  | nil =>
    have he : undo [] f = f := by simpa [product] using cancel (Walk.nil p) f
    rwa [he]
  | @cons p q r e L he h ih =>
    have hh : Walk p [e] q := .cons he (.nil _)
    rw [show e::L = [e]++L from rfl,undo_append hh h]
    apply ih (he.valid hp)
    unfold Signed at hs ⊢
    rw [undo_height hh hp,product,List.map_singleton,List.prod_singleton]
    rcases hs with h₁|h₂
    · left
      intro m
      rw [Pairs.apply_row,Pairs.move]
      split
      · exact add_nonneg (h₁ _) (h₁ _)
      exact h₁ _
    right
    intro m
    rw [Pairs.apply_row,Pairs.move]
    split
    · exact add_nonpos (h₂ _) (h₂ _)
    exact h₂ _

theorem earlier (h : Walk p M q) (h' : Walk q L r) (hp : p.Valid)
    (hn : ¬ Signed r (undo (M++L) f)) : ¬ Signed q (undo M f) := by
  rw [undo_append h h'] at hn
  exact fun hh ↦ hn (signs h' (h.valid hp) hh)

end Shale

end Flint
end Harbor
end RankBand
end PMix.Fixed
