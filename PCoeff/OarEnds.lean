module

public import PCoeff.OarLink

/-! # The endpoint constraints for nonnegative multiplicity -/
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

namespace PrismPair
variable {L J : ℝ}

variable {P Q : Span}


theorem two_anchors (hp : Standard p) (hx : ∀ i, 0 < x i) (ha : a ∈ base x)
    (h₁ : Run p x f n s a) (h₂ : Run p x g l s b)
    (hg : p.jump g = p.jump f)
    (hm : a-d ∈ base x) (hu : a-d < position p.top x i) (ht : position p.top x i ≤ a) :
    shade (p.iet x) n l a b d 0 = 0 ∧
    (∃ r, a-d < r ∧ 0 ≤ r ∧ delta (p.iet x) l n b a r = 0) ∧
    ∃ r, r ≤ a ∧ r ≤ ∑ i, x i ∧
      delta (p.iet x) l n b a r = shade (p.iet x) n l a b d (∑ i, x i) := by
  obtain ⟨hp,h,w,L,R,_,hl,hr⟩ := hp
  have he : p.top = (h::L)++[w] := hl
  have hh : p.bottom = (w::R)++[h] := hr
  have h₀ : position p.top x h = 0 := by simp [hl,position]
  obtain ⟨h₃,h₄⟩ := locate hp hx ha he hl hm.1 hu ht
  refine ⟨?_,⟨_,h₃,hm.1.trans h₃.le,?_⟩,x h,h₄,h₄.trans ha.2.le,?_⟩
  · rw [shade,delta,← h₀,h₂.left hp hx,h₁.left hp hx,h₀]
    rw [band,probe,probe,ite_eq_right hm.1.not_gt,ite_eq_right ha.1.not_gt]
    simp [hl,position]
  · rw [delta,h₂.left hp hx,h₁.left hp hx]
    have hv := congrFun hg w
    simp only [Rows.jump,hr,position,↓reduceIte] at hv
    linarith only [hv]
  rw [delta,at_second hp hx h₂ hl hh,at_second hp hx h₁ hl hh,shade,delta,
    at_full hp hx h₂ he,at_full hp hx h₁ he,hg,band,probe,probe,ite_eq_left hm.2,ite_eq_left ha.2]
  ring

theorem Link.bounds (h : Link p x P Q m n) :
    shade (p.iet x) m n P.hi P.lo (P.hi-P.lo) 0 = 0 ∧
    (∃ r, P.lo < r ∧ 0 ≤ r ∧ delta (p.iet x) n m P.lo P.hi r = 0) ∧
    ∃ r, r ≤ P.hi ∧ r ≤ ∑ i, x i ∧
      delta (p.iet x) n m P.lo P.hi r =
        shade (p.iet x) m n P.hi P.lo (P.hi-P.lo) (∑ i, x i) := by
  obtain ⟨f,g,h₁,h₂,hg⟩ := h.arcs
  obtain ⟨i,hi,hi'⟩ := h.cut
  have ht := two_anchors h.valid h.pos h.hi h₁ h₂ hg (d:=P.hi-P.lo)
    (by rw [sub_sub_cancel]; exact h.lo)
    (by rwa [sub_sub_cancel] : P.hi-(P.hi-P.lo) < position p.top x i) hi'
  simp only [shade,band,sub_sub_cancel] at ht ⊢
  exact ht

theorem Link.full (h : Link p x P Q m n) :
    shade (p.iet x) m n P.hi P.lo (P.hi-P.lo) (∑ i, x i) = (n:ℝ)-m := by
  obtain ⟨f,g,h₁,h₂,_⟩ := h.arcs
  obtain ⟨hp,o,w,L,_,_,hl,_⟩ := h.valid
  have he : p.top = (o::L)++[w] := hl
  rw [shade,delta,at_full hp h.pos h₂ he,at_full hp h.pos h₁ he,band,sub_sub_cancel,
    probe,probe,ite_eq_left h.lo.2,ite_eq_left h.hi.2]
  ring

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed
