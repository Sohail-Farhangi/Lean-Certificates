module

public import PCoeff.BankFloor
public import PCoeff.HarborRim
public import PCoeff.MosaicStride

/-! # A block of turns contained in one column -/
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

open Prism.Hinge Prism.Hinge.Strand
variable {G : Set ℝ} {A : List (Fin k)}

variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {y X v τ : Fin k → ℝ} {K : ℝ}


namespace Lilt
open Prism Harbor Traverse Traverse.Region PMix.Fixed.Order
variable {M N : ℕ} {g e E : ℝ} {B C : List (Fin k)}


theorem turns (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hi : p.jump x i = -g) (hg : 0 ≤ g)
    (ha : a ∈ piece p.top x i) (hb : a-n*g ∈ piece p.top x i) :
    follows p x (List.replicate n i) a (a-n*g) := by
  induction n generalizing a with
  | zero => simp [follows]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← sub_sub,sub_right_comm] at hb ⊢
    rw [List.replicate_succ,follows,hp.iet_apply hx ha]
    refine ⟨ha,?_⟩
    rw [show position p.bottom x i-position p.top x i = -g from hi,← sub_eq_add_neg]
    refine ih ⟨?_,(sub_le_self _ hg).trans_lt ha.2⟩ hb
    exact hb.1.trans (sub_le_self _ (by positivity))

theorem advance (hp : p.Valid) (hx : ∀ i, 0 < x i) (hi : p.jump x i = -g)
    (hg : 0 ≤ g) (ha : a ∈ piece p.top x i) (hb : a-n*g ∈ piece p.top x i)
    (hm : Match p x f b a) :
    Match p x (f+vector (List.replicate n i)) b (a-n*g) := by
  obtain ⟨U,hu,h₁,h₂⟩ := hm
  exact ⟨_,by simp [hu],follow_add h₁ (turns hp hx hi hg ha hb),
    by rw [append_vector,add_sub_add_right_eq_sub]; exact h₂⟩

end Lilt
end RankBand
end PMix.Fixed
