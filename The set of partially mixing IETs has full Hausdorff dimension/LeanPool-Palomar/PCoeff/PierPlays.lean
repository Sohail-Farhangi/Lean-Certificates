module

public import PCoeff.PierStable

/-! # Ranks without a change of marked label -/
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

namespace Strand
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Defect Peak PMix.Window
variable {π : Equiv.Perm (Fin k)} {T : Shining π} {g : ℝ}


open Peak.Channeled.Spot Peak.Channeled

variable {H : Block T.row T.L T.R 1} {f b' : Fin k → ℝ}

open Riding.Sea RankBand Traverse
variable {τ : ℝ}

variable {δ' R' : ℝ}

open Basin.Moor
variable {W : List (Fin k)}


namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Pier
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom


theorem light (hd : 0 ≤ d) (hR : 0 ≤ R) (hh : v i ≤ z j) (hi : lit v i d R) :
    lit z j d R := le_trans hi (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hd) hR)

theorem reserved (hc : count Y z d R ≤ count y v d R) (ha : ¬ nearby q y v d R)
    (ha' : ¬ rival q i d y) (hb : rival r j d Y) :
    level r Y z j d R < level q y v i d R := by
  rw [level,level,ite_eq_left hb,ite_eq_right ha,ite_eq_right ha']
  split <;> omega

theorem away (hi : lit v i d R) (he : Ends q i j)
    (hj : d ≤ y j → lit v j d R) : ¬ nearby q y v d R := by
  rintro ⟨m,n,hh,hm,hn⟩
  rcases hh.eq_or_swap he with ⟨h,_⟩|⟨h,_⟩
  · subst m; exact hn hi
  subst m; exact hn (hj hm)

theorem plays (h : Step q e r) (hw : WidthStep e y Y) (hne : i ≠ e.winner)
    (hv : v ≤ z) (hg : v e.winner ≤ z e.loser) (hd : 0 ≤ d) (hR : 0 ≤ R) :
    level r Y z i d R ≤ level q y v i d R := by
  have hw' : Widths [e] y Y := ⟨_,hw,(h.width_iff.mp hw).1,rfl⟩
  have hc := dwindles hw' hd hR hv
  rcases hc.eq_or_lt with he|he
  · have hs := keep hw' hd hR hv he.ge
    have hr : nearby q y v d R → nearby r Y z d R := by
      rintro ⟨m,n,hm,h₁,h₂⟩
      obtain ⟨w,_,hh⟩ := h.carries
      refine ⟨e.winner,w,hh,hs.broad _ ?_,?_⟩
      · rcases hm.eq_or_swap h.ends with ⟨h₀,_⟩|⟨h₀,_⟩
        · rwa [← h₀]
        rw [h₀] at h₁
        exact h₁.trans hw.2.1.le
      intro hl
      have hl' := hs.mark _ hl
      rcases hm.eq_or_swap h.ends with ⟨h₀,_⟩|⟨h₀,_⟩
      · subst m; exact h₂ hl'
      subst m; exact h₂ (hs.mark _ (light hd hR hg hl'))
    have hf := Boom.forward (d:=d) h hw hne
    have ha := Finset.eq_of_subset_of_card_le (live_le d hw') (Finset.card_le_card
      (show live d y ⊆ live d Y by
        intro m hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs.broad _ (Finset.mem_filter.mp hm).2⟩))
    unfold fuel at hf
    rw [ha] at hf
    have hr' : (if nearby r Y z d R then 0 else 2 : ℕ) ≤
        if nearby q y v d R then 0 else 2 := by split_ifs <;> grind
    unfold level
    omega
  exact (lower_level he).le

end Pier

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
