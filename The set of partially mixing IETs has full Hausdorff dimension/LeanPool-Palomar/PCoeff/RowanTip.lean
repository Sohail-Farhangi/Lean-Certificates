module

public import PCoeff.RowanBefore

/-! # Taking the last active descendant before the target -/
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
namespace Rowan
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier

open Ash
variable {wn : ℕ → ℝ}

open Elm

open Yew
variable {B₀ : ℝ} {p₁ : Rows (Fin k)} {v₁ : Space k}


theorem tip (hc : Survey T H x z f d R u) (hs : Elm.Scale wn)
    (hB : B₀ ≤ wn 0)
    (h : Walk T.row M q) (hw : Widths M (widthMap H x) y)
    (hl : Walk q l r) (hY : Widths l y Y)
    (he : Beyond r Y (undo (M++l) z) o l i d R B₀)
    (hi : Active q y (undo M z) i d R wn)
    (h₀ : l.length ≤ n₀) :
    ∃ p N X j J, Tip T H x z f d R u wn p N X j ∧ N++J = M++l ∧ Walk p J r ∧
      Widths J X Y ∧ Beyond r Y (undo (N++J) z) o J j d R B₀ := by
  induction n₀ generalizing q M y i l with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h₀)
    have hh := hY.2
    have ha : B₀*d ≤ y i := (mul_le_mul_of_nonneg_right
      (hB.trans (hs.mono (Nat.zero_le _))) hc.pos.le).trans hi.2
    cases hl
    rw [List.append_nil] at he
    exact (he.2 i (Bend.self ..) (by rwa [← hh]) hi.1).elim
  | succ n ih =>
    by_cases ha : ∀ {p N X j}, Walk q N p → Widths N y X → N ≠ [] →
        i ∈ itinerary N j → ¬ Active p X (undo N (undo M z)) j d R wn
    · exact ⟨q,M,y,i,l,⟨hc,hs,h,hw,hi,ha⟩,rfl,hl,hY,he⟩
    push Not at ha
    obtain ⟨p,N,X,j,hp,hX,hn,hit,hj⟩ := ha
    have h₁ : B₀*d ≤ X j := (mul_le_mul_of_nonneg_right
      (hB.trans (hs.mono (Nat.zero_le _))) hc.pos.le).trans hj.2
    obtain ⟨J,rfl,hJ,hJ'⟩ := through hc h hl hY he hi.1 hp hX hit h₁
    have h₂ := he.pass hit
    rw [← List.append_assoc] at h₂ ⊢
    rw [← undo_append h hp] at hj
    refine ih (h.append hp) (widen h hw hp hX) hJ hJ' h₂ hj ?_
    rw [List.length_append] at h₀
    have := List.length_pos_iff.mpr hn
    omega

end Rowan

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
