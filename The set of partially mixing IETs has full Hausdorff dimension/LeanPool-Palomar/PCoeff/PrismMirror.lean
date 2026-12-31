module

public import PCoeff.PrismOrigin

/-! # The reversing order is standard -/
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


theorem fin_flip (k : ℕ) :
    (List.finRange k).map (Fin.revPerm (n := k)).symm = (List.finRange k).reverse := by
  apply List.ext_getElem
  · simp
  intro a ha hb
  apply Fin.ext
  simp [Fin.revPerm,Fin.rev]
  omega

theorem fin_ends (n : ℕ) :
    ∃ A : List (Fin (n+2)), List.finRange (n+2) = 0 :: (A ++ [Fin.last (n+1)]) := by
  rw [List.finRange_succ,List.finRange_succ_last,List.map_append]
  exact ⟨((List.finRange n).map Fin.castSucc).map Fin.succ,rfl⟩

theorem mirror (n : ℕ) : Standard (initial (Fin.revPerm (n := n+2))) := by
  obtain ⟨A,hA⟩ := fin_ends n
  refine ⟨valid _,0,Fin.last (n+1),A,A.reverse,by simp,hA,?_⟩
  rw [initial,fin_flip,hA]
  simp

theorem Solitary.forward (hs : Solitary p) (h : Reach p q) : Solitary q := by
  obtain ⟨l,hl⟩ := h
  rintro r ⟨v,hv⟩
  exact hs r ⟨_,hl.append hv⟩

end Prism
end PMix.Fixed
