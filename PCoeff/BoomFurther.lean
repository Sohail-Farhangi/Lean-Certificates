module

public import PCoeff.BoomLower

/-! # Converting rank into the remaining width needed from a marked column -/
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


def target (q : Rows (Fin k)) (i : Fin k) (y : Space k) (K d : ℝ) :=
  (K+3*(fuel q i d y:ℝ))*d

def Further (q : Rows (Fin k)) (y v : Space k) (i : Fin k) (d K : ℝ) : Prop :=
  ∃ r l Y j, Walk q l r ∧ Widths l y Y ∧ l ≠ [] ∧
    target r j Y K d ≤ Y j ∧ height q v i ≤ height r (undo l v) j

theorem Lower.further (hl : Lower q y v i d) (hp : 0 ≤ d)
    (ht : target q i y K d ≤ y i) : Further q y v i d K := by
  obtain ⟨r,l,Y,j,h,hw,hn,hf,hh,hj⟩ := hl
  refine ⟨r,l,Y,j,h,hw,hn,?_,hj⟩
  have he : (fuel r j d Y:ℝ)+1 ≤ fuel q i d y := by exact_mod_cast hf
  unfold target at ht ⊢
  linarith only [ht,hh,mul_le_mul_of_nonneg_right he hp]

theorem carry (h : Step q e r) (hw : WidthStep e y Y) (hq : q.Valid) (hv : v ∈ cone q)
    (hne : i ≠ e.winner) (hp : 0 ≤ d) (ht : target q i y K d ≤ y i) :
    Further q y v i d K := by
  have h₀ : Walk q [e] r := .cons h (.nil _)
  have hh := height_mono h₀ hq hv i
  refine ⟨_,_,_,i,h₀,⟨Y,hw,(h.width_iff.mp hw).1,rfl⟩,by simp,?_,hh⟩
  rw [hw.2.2.2 _ hne]
  have he : (fuel r i d Y:ℝ) ≤ fuel q i d y := by exact_mod_cast forward h hw hne
  exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ)≤3))) hp).trans ht

end Boom

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
