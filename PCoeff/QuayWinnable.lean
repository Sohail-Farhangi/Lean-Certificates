module

public import PCoeff.QuayBill
public import PCoeff.DeckIsolate
public import PCoeff.DeckSuffix

/-! # All gap widths are small if the whole gap can already be won -/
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


theorem winnable (hk : 4 ≤ k) (hr : Solitary T.row)
    (hx : Entrance T x z) (hu : 0 < u) (hf : Above T.row x z f (1-u))
    (h : Walk T.row l q) (hw : Widths l x y)
    (hs : s = T.row.jump x ⬝ᵥ f) (hd : 0 < |s|) (hR : 0 ≤ R)
    (hb : 2*R*wallRate T*u < 1)
    (ho : Break (face β q) i j A B C D₁ y (direct β (undo l z)) |s| R)
    (hl : 2*spanLen D₁ y ≤ |s|) :
    ∀ m ∈ Basin.outer i j, m ∉ C.toFinset → y m ≤ levy T R*u*|s| := by
  have he : spanLen (D₁++[j]) y < y i := by
    simp only [spanLen,List.map_append,List.map_singleton,List.sum_append,
      List.sum_singleton] at hl ⊢
    linarith only [hl,ho.gap,hd]
  have ht := ho.rows.top
  have hg := ho.rows.bot
  have hor : ∃ σ, q = orient σ ((A++j::B)++[i]) (C++i::([]++(D₁++[j]))) := by
    cases q with | mk U V =>
    cases β
    · refine ⟨.top,?_⟩
      change U = _ at ht
      change V = _ at hg
      subst U V; simp [orient]
    refine ⟨.bottom,?_⟩
    change V = _ at ht
    change U = _ at hg
    subst U V; simp [orient]
  obtain ⟨σ,hσ⟩ := hor
  have hh := Deck.suffix hk hr hx hu.le hf h hw hs hd hσ he
  have hy := (h.width_iff.mp hw).1
  have hi := ho.high
  rw [face_height] at hi
  have hg' : wallRate T*u < height q (undo l z) i * |s| := by
    by_contra! hn
    linarith only [hb,hi,mul_le_mul_of_nonneg_left hn hR]
  have hp := Deck.isolate hd hy (hx.ahead h i) hh hg' (by simp : j ∈ (D₁++[j]).toFinset) ho.broad
  intro m hm hm'
  have hm₁ : m ∈ D₁ := List.mem_toFinset.mp (by
    rw [ho.rows.right.2.1]; exact Finset.mem_sdiff.mpr ⟨hm,hm'⟩)
  have hm₂ := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hm).1,
    (by simp [hm₁] : m ∈ (D₁++[j]).toFinset)⟩
  have ha := (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=y)
    (fun n _ ↦ (hy n).le) hm₂) (hx.ahead h i).le).trans hp
  have hw' : R*wallRate T ≤ levy T R := le_trans
    (mul_le_mul_of_nonneg_right (show R ≤ tariff R by unfold tariff; nlinarith)
      (zero_le_two.trans (wallRate_large T).le)) (le_max_right ..)
  refine le_trans (b:=R*wallRate T*u*|s|) ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw' hu.le) hd.le)
  linarith only [mul_le_mul_of_nonneg_right hi (hy m).le,
    mul_le_mul_of_nonneg_right ha (mul_nonneg hR hd.le)]

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
