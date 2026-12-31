module

public import PCoeff.ReefSwap
public import PCoeff.ReefOpposed
public import PCoeff.ReefOpposite

/-! # Both possible orientations of the short prefixes -/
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

namespace Landing
variable (h : Landing T p i j A B C D₁ x z R s u)
include h


theorem covering (hp : ¬ Order.split p) (hu : u ∈ Ioc (0:ℝ) 1)
    (he : Gully.Check p x z s u)
    (hi : 2 ≤ margin T R * (height p z i * |s|))
    (hj : 2 ≤ margin T R * (height p z j * |s|))
    (ho : Opposed p z i j |s| (wallRate T*u))
    (hn : (C.toFinset \ A.toFinset).Nonempty) :
    ∃ X, Loch.Window p i j x z X (Loch.Point.cost (margin T R)) u := by
  have hw := h.sloped hu.1.le
  rcases ho with ⟨hf,hg⟩|⟨hf,hg⟩
  · exact ⟨_,h.rows.full (fixed_glint h.rows h.cone he h.short h.other hi hj)
      hw h.cone h.frame hu hp hn (h.payable hu.1.le hf) (h.payable hu.1.le hg)⟩
  exact ⟨_,h.rows.opposite hw h.cone hu hp (h.payable hu.1.le hf) (h.payable hu.1.le hg)⟩

theorem decide (hp : ¬ Order.split p) (hu : u ∈ Ioc (0:ℝ) 1)
    (he : Gully.Check p x z s u)
    (hi : 2 ≤ margin T R * (height p z i * |s|))
    (hj : 2 ≤ margin T R * (height p z j * |s|))
    (ho : Opposed p z i j |s| (wallRate T*u)) :
    Facing p x z i j |s| R u ∨ ∃ m n X, m ≠ n ∧
    Loch.Window p m n x z X (Loch.Point.cost (margin T R)) u := by
  by_cases ha : A ≠ [] ∨ C ≠ []
  · have hs := h.rows.distinct hp ha
    by_cases hn : C.toFinset ⊆ A.toFinset
    · have hm := Finset.not_subset.mp (fun hh ↦ hs (Finset.Subset.antisymm hh hn))
      obtain ⟨l,hl,hl'⟩ := hm
      obtain ⟨X,hX⟩ := h.swap.covering (unsplit true hp) hu he.swap
        (by rwa [Mirror.vertical]) (by rwa [Mirror.vertical]) (opposed_swap ho)
        ⟨l,Finset.mem_sdiff.mpr ⟨hl,hl'⟩⟩
      exact .inr ⟨j,i,X,h.rows.different.symm,reflectWindow hX⟩
    obtain ⟨l,hl,hl'⟩ := Finset.not_subset.mp hn
    obtain ⟨X,hX⟩ := h.covering hp hu he hi hj ho ⟨l,Finset.mem_sdiff.mpr ⟨hl,hl'⟩⟩
    exact .inr ⟨i,j,X,h.rows.different,hX⟩
  push Not at ha
  obtain ⟨rfl,rfl⟩ := ha
  exact .inl h.standard

end Landing

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
