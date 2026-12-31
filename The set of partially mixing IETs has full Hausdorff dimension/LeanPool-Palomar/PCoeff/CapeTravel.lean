module

public import PCoeff.CapeWake

/-! # The comparison spends a positive amount of scaled time in the gap -/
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
namespace Cape
variable {E₀ : ℝ}


open Absolute.Frame
variable {n₀ N₀ : ℕ}

open Helm Cliff
variable {K L : ℝ}

open Boom

open Pier
variable {D F₀' : ℝ}

open Riding.Wake
variable {A₀ J₀ : ℕ} {b₁ c₁ h₁ : ℝ}

theorem travel (he : Entrance T x z) (h : Walk T.row M q) (hw : Widths M x y)
    (hn : ¬ Signed q (undo M f)) (ht : 0 ≤ height T.row z ⬝ᵥ f)
    (hq : q = orient σ (A++[i]) (B++i::W)) (hi : c = height q (undo M z) i)
    (hs : d = |T.row.jump x ⬝ᵥ f|) (hd : 0 < d) (hd' : d ≤ D)
    (hg : spanLen W y ≤ k*D) (hc : c ≤ t) (ha : Bank.cap k D t < (y i-D)*c)
    (hu : missed T.row x f ≤ D*t/2) :
    D*t/2 < (height T.row z ⬝ᵥ f) * spanLen W y := by
  have hh := he.ahead h i
  have hh' : 0 < c := by rwa [hi]
  have h₀ := Deck.delay he h hw hn ht hq (nonempty (h.valid T.standard.1) hq hh)
  rw [← hi,← hs] at h₀
  have hf := mul_le_mul hg hc hh'.le (by have := hd.trans_le hd'; positivity)
  have hp : D*t/2 < (height T.row z ⬝ᵥ f) * spanLen W y := by
    unfold Bank.cap at ha
    linarith only [ha,hf,h₀,
      mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (k:ℝ)+1),
      mul_le_mul_of_nonneg_right hd' hh'.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (mul_nonneg (hd.trans_le hd').le
        (hh'.le.trans hc))]
  exact hp

theorem ends_of_rows (hq : q = orient σ (A++[i]) (B++i::W)) (hn : W ≠ []) :
    ∃ j, Ends q i j := by
  obtain ⟨U,j,rfl⟩ : ∃ U j, W = U ++ [j] := by
    clear hq
    induction W using List.reverseRecOn with
    | nil => contradiction
    | append_singleton U j _ => exact ⟨U,j,rfl⟩
  exact ⟨j,σ,A,B++i::U,by simp [hq,List.append_assoc]⟩

end Cape

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
