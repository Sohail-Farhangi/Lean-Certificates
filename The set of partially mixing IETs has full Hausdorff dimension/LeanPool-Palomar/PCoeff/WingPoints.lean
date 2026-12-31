module

public import PCoeff.WingJoin
public import PCoeff.ThreadEqual

/-! # Joining arbitrary points of the two geometric parameter sets -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial Radial.Plant LocalTest PMix.Rauzy PMix.Marker
open Return Suspend Tape Pressure Deck Peak PMix.Wedge
open Real (exp)
variable {k : ℕ} {π : Equiv.Perm (Fin k)} {S : Shining π} {K L T ρ : ℝ} {n : ℕ}

namespace Wings
variable (W : Wings S K L T n) {Y : ℤ → Box S} {s i : ℤ} {m j : ℕ}

def points (b : Bool) := param S.cut S.standard W.item b '' W.allows b

theorem realize {x y : Space k} (hx : x ∈ W.points false) (hy : y ∈ W.points true)
    (z : Box S) :
    ∃ Y, W.Joined Y ∧ Y 0 = z ∧ point S.cut S.standard Y 1 false = x ∧
      point S.cut S.standard Y 0 true = y := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  let Y (i : ℤ) := if i = 0 then z else if i < 0 then W.item (v (-i-1).toNat)
    else W.item (u (i-1).toNat)
  have hr : Along Y W.item 1 false u := by
    intro j
    change Y (1+j) = W.item (u j)
    unfold Y
    rw [ite_eq_right (by omega),ite_eq_right (by omega),show (1+(j:ℤ)-1).toNat = j by omega]
  have hl : Along Y W.item 0 true v := by
    intro j
    change Y (0-j-1) = W.item (v j)
    unfold Y
    rw [ite_eq_right (by omega),ite_eq_left (by omega),show (-(0-(j:ℤ)-1)-1).toNat = j by omega]
  refine ⟨Y,?_,by simp [Y],equal S.cut S.standard S.clean S.margin hr (along_extend _ _ _),
    equal S.cut S.standard S.clean S.margin hl (along_extend _ _ _)⟩
  rintro (_|_)
  · exact ⟨u,hu,hr⟩
  · exact ⟨v,hv,hl⟩

end Wings

end Thread

end PMix.Fixed
