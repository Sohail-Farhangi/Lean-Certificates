module

public import PCoeff.FlintUnchanged

/-! # A pole of strictly smaller time must reach a terminal position -/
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
open Prism.Hinge.Strand Matrix
variable {w : Fin k} {A B : List (Fin k)} {g : Fin k → ℝ}


theorem touch {N : List (Arrow (Fin k))} (h : Walk p M q) (hw : Widths M x y)
    (hr : Walk q N r) (hy : Widths N y v) (hne : pole M i ≠ pole (M++N) i) :
    ∃ q' L y' j, L <+: M++N ∧ Walk p L q' ∧ Widths L x y' ∧ Ends q' i j ∧
      pole M i = pole L i ∧ y i = y' i := by
  induction hr generalizing M y with
  | nil => exact (hne (by simp)).elim
  | @cons q u r e N hs ht ih =>
    rcases eq_or_ne e.winner i with he|he
    · subst i
      exact ⟨q,M,y,_,⟨_,rfl⟩,h,hw,hs.ends,rfl,rfl⟩
    rcases eq_or_ne e.loser i with hf|hf
    · subst i
      exact ⟨q,M,y,_,⟨_,rfl⟩,h,hw,hs.ends.swap,rfl,rfl⟩
    obtain ⟨Y,hY,hv⟩ := hy
    have hl : Walk q [e] u := .cons hs (.nil _)
    have hc := h.append hl
    have hy' : Widths [e] y Y := ⟨_,hY,hv.positive,rfl⟩
    have hx : Widths (M++[e]) x Y := hc.width_iff.mpr
      ⟨hv.positive,by rw [product_append,← mulVec_mulVec,
        ← (hl.width_iff.mp hy').2,← (h.width_iff.mp hw).2]⟩
    have hh := unchanged hf M
    rw [show M++e::N = (M++[e])++N by simp] at hne ⊢
    rw [hh] at hne
    obtain ⟨q',L,y',j,hL,hq,hy,he',hp',hh'⟩ := ih hc hx hv hne
    exact ⟨q',L,y',j,hL,hq,hy,he',hh.trans hp',(hY.2.2.2 i he.symm).symm.trans hh'⟩

end Flint
end Harbor
end RankBand
end PMix.Fixed
