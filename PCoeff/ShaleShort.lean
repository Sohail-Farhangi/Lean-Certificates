module

public import PCoeff.ShaleTwice

/-! # A broad opponent screened by small losses has a short tower -/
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

open Basin.Moor.Loch.Point Riding.Sea.Shoal
namespace Bay
variable {D₁ : List (Fin k)}

open Harbor Flint
namespace Cliff
variable {E₀ : ℝ}


theorem Chill.short (hc : Chill T x z f d R u) (h : Walk T.row l q)
    (hw : Widths l x y) (hn : ¬ Signed q (undo l f))
    (hh : WindowCost q y (undo l z) d (height T.row z ⬝ᵥ f) R (wallRate T*u))
    (hq : q = orient σ (A++[i]) (B++i::((C++[j])++W))) (hne : i ≠ j) (hj' : j ∉ W)
    (hi : 1 ≤ R * (height q (undo l z) i * d))
    (he : missed T.row x f < height q (undo l z) i * d)
    (hj : d ≤ y j) (hW : ∀ m ∈ W, y m ≤ R*d)
    (hlim : 2*d + spanLen W y ≤ y i) :
    R * (height q (undo l z) j * d) < 1 := by
  by_contra! hj₁
  have hy := (h.width_iff.mp hw).1
  obtain ⟨h₀,Y,h',hw',hi',hY⟩ := steer (h.valid T.standard.1) hy hq
    (by linarith only [hc.pos,hlim])
  have hu := he.trans_le (mul_le_mul_of_nonneg_left
    (show d ≤ Y i-d by linarith only [hi',hlim]) (hc.entrance.ahead h i).le)
  have h₁ := hc.guard h hw (terminal hq) hn h' hw' h₀
    (hi'.le.trans (sub_le_self _ (spanLen_nonneg _ hy))) hY hW hh hu
  rw [← stable T.standard.1 h h₀ h₀ h' z] at hi
  have hl : orient σ (A++[i]) (B++i::(W++(C++[j]))) =
      orient σ (A++[i]) (B++i::((W++C)++[j])) := by rw [List.append_assoc W]
  rw [← stable T.standard.1 h h₀ hj' h' z] at hj₁
  obtain ⟨m,n,ht⟩ := twice hl hne hi hj₁
    (show d ≤ Y i by linarith only [hi',hc.pos,hlim]) (hj.trans_eq (hY _ hne.symm).symm)
  exact h₁ m n ht

end Cliff

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
