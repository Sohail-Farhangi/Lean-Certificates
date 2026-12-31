module

public import PCoeff.HelmAdvance
public import PCoeff.ShaleTrace

/-! # Moving a tall label to its first terminal position without increasing any width -/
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
namespace Boom
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

theorem approach {N : List (Arrow (Fin k))} (h : Walk p M q) (hw : Widths M x y)
    (hr : Walk q N r) (hy : Widths N y v) (hne : pole M i ≠ pole (M++N) i) :
    ∃ q' L y' j, L <+: M++N ∧ Walk p L q' ∧ Widths L x y' ∧ Ends q' i j ∧
      pole M i = pole L i ∧ y i = y' i ∧ ∀ m, y' m ≤ y m := by
  induction hr generalizing M y with
  | nil => exact (hne (by simp)).elim
  | @cons q u r e N hs ht ih =>
    rcases eq_or_ne e.winner i with he|he
    · subst i
      exact ⟨q,M,y,_,⟨_,rfl⟩,h,hw,hs.ends,rfl,rfl,fun _ ↦ le_rfl⟩
    rcases eq_or_ne e.loser i with hf|hf
    · subst i
      exact ⟨q,M,y,_,⟨_,rfl⟩,h,hw,hs.ends.swap,rfl,rfl,fun _ ↦ le_rfl⟩
    obtain ⟨Y,hY,hv⟩ := hy
    have hl : Walk q [e] u := .cons hs (.nil _)
    have hc := h.append hl
    have hy' : Widths [e] y Y := ⟨_,hY,hv.positive,rfl⟩
    have hx : Widths (M++[e]) x Y := hc.width_iff.mpr
      ⟨hv.positive,by rw [product_append,← mulVec_mulVec,
        ← (hl.width_iff.mp hy').2,← (h.width_iff.mp hw).2]⟩
    have hh := Flint.unchanged hf M
    rw [show M++e::N = (M++[e])++N by simp] at hne ⊢
    rw [hh] at hne
    obtain ⟨q',L,y',j,hL,hq,hy,he',hp',hh',h₀⟩ := ih hc hx hv hne
    exact ⟨q',L,y',j,hL,hq,hy,he',hh.trans hp',(hY.2.2.2 i he.symm).symm.trans hh',
      fun m ↦ (h₀ m).trans (Edge.width_mono hy' m)⟩


end Boom

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
