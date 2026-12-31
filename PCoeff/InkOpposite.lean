module

public import PCoeff.InkKnock
public import PCoeff.InkOnset
public import PCoeff.StandardArena

/-! # Opposite last steps lead to a pair of identical roofs -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Ink
variable {F' : ℝ → ℝ} {n : ℕ} {y : Fin k → ℝ} {C D E : List (Fin k)}


theorem flipDelta (i j w : Fin k) : delta [i,j] w = delta [j,i] w := by
  rw [triple,triple,add_comm]

theorem opposite (hs : Solitary r) (hr : Standard r) (h : Reach r p)
    (hi : i ≠ j) (hiw : i ≠ w) (hjw : j ≠ w)
    (he : height p (delta [i,j] w) = 0)
    (ht : LastEdge p.top (delta [i,j] w) i)
    (hb : LastEdge p.bottom (delta [i,j] w) j) : False := by
  obtain ⟨_,ha⟩ := standard_arena hr
  have hi' : delta [i,j] w i ≠ 0 := by simp [triple,hi,hiw]
  have hj' : delta [i,j] w j ≠ 0 := by simp [triple,hi.symm,hjw]
  obtain ⟨p',_,⟨_,hg,_⟩,hg'⟩ := ha.showAt p h i
  obtain ⟨q,hq,hd,h₁,h₂,m,A,hm,hh⟩ :=
    onward (h.valid hr.1) he hg (meets_of_ends hg' hi')
  have hqr := chain h hq
  have hv := hqr.valid hr.1
  have ho : Solitary q := fun _ hw ↦ hs _ (chain hqr hw)
  rw [mark hi',h₁,← mark hi'] at ht
  rw [mark hj',h₂,← mark hj'] at hb
  rcases hh with htop|hbot
  · rw [htop] at ht
    obtain rfl := visible ht hm hi'
    refine knock (A:=A) .top hi hjw.symm hiw ho hv ?_ hb hd
    cases q; exact congrArg₂ Rows.mk htop rfl
  · rw [hbot] at hb
    obtain rfl := visible hb hm hj'
    rw [flipDelta] at hd ht
    refine knock (A:=A) .bottom hi.symm hiw.symm hjw ho hv ?_ ht hd
    cases q; exact congrArg₂ Rows.mk rfl hbot

end Ink

end Hinge

end Prism
end PMix.Fixed
