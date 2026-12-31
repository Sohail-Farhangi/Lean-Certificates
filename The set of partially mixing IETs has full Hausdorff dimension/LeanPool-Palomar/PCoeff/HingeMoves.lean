module

public import PCoeff.HingeLoop
public import PCoeff.TwinCount

/-! # The repeated winner and the sign at the end of its move -/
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


variable {e : Arrow (Fin k)} {y : Fin k → ℝ}

def arrow (i w : Fin k) : Arrow (Fin k) := ⟨.top,w,i⟩

theorem Loop.step (L : Loop p i w) : Step p (arrow i w) p := by
  obtain ⟨A,ht⟩ := L.top
  obtain ⟨B,hb⟩ := L.bottom
  have h := L.valid.2.1
  rw [hb] at h
  have hw : w ∉ B := fun h' ↦ h.disjoint h' (by simp)
  have he : p = orient .top (A++[w]) (B++[w,i]) := by
    cases p
    exact congrArg₂ Rows.mk ht hb
  exact ⟨L.ne.symm,A,B,[],hw,by simp,he,he⟩

theorem Loop.choice (L : Loop p i w) (h : Step p e q) (hx : WidthStep e x y)
    (hl : x i < x w) : e = arrow i w ∧ q = p := by
  apply h.unique L.step
  cases h' : e.side with
  | top => rfl
  | bottom =>
    obtain ⟨B,hb⟩ := L.bottom
    have hs : ∃ A, p.bottom = A ++ [e.winner] := by
      obtain ⟨_,A,_,_,_,_,ha,_⟩ := h
      exact ⟨A,by rw [ha,h']; rfl⟩
    obtain ⟨A,ha⟩ := hs
    have hi : e.winner = i := last_eq (A:=A) (B:=B++[w]) (ha.symm.trans (by simp [hb]))
    rcases h.ends.eq_or_swap L.step.ends with hh|hh
    · exact (L.ne (hi.symm.trans hh.1)).elim
    have hw : e.loser = w := hh.2
    have ht := hx.2.1
    rw [hi,hw] at ht
    exact (hl.not_ge ht.le).elim

theorem Loop.nonpos (L : Loop p i w) (hz : (arrow i w).matrix ℝ *ᵥ z ∈ cone p) :
    (∑ j, z j) ≤ 0 := by
  rw [← (signed L.step L.valid z).lose_tail]
  exact neg_nonneg.mp (hz.2 i)

end Hinge

end Prism
end PMix.Fixed
