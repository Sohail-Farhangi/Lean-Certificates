module

public import PCoeff.WrenPeak
public import PCoeff.WrenQuiet

/-! # Record of a single run with its first loser -/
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
namespace Wren
open Gate.Deck
variable {D F K L H₀ A₀ G₀ : ℝ} {h₀ h₁ : Space k} {ρ : Side} {e' : Arrow (Fin k)}

structure Run (p : Rows (Fin k)) (e : Arrow (Fin k)) (W : List (Fin k))
    (x y v z : Space k) : Prop where
  shape : ∃ A B, p = orient e.side (A++[e.winner]) (B++e.winner::W)
  alone : e.winner ∉ W
  simple : W.Nodup
  first : e.loser ∈ W
  widths : ∀ m, m ≠ e.winner → y m = x m
  rest : ∀ m, m ∉ W → z m = v m
  payments : ∀ m ∈ W, z m - v m ≤ z e.loser - v e.loser ∧
    z e.loser - v e.loser ≤ z m - v m + v e.winner

theorem data (h : Walk p (e::l) q) (hp : p.Valid)
    (hw : Widths (e::l) x y) (hz : z ∈ cone p) (hs : fixed e.side (e::l)) :
    ∃ W, Run p e W x y (height p z) (height q (undo (e::l) z)) := by
  have h₀ : ∃ A B U, e.winner ∉ B ∧
      p = orient e.side (A++[e.winner]) (B++e.winner::(U++[e.loser])) := by
    cases h with
    | cons he _ =>
      obtain ⟨_,A,B,U,hb,_,ht,_⟩ := he
      exact ⟨A,B,U,hb,ht⟩
  obtain ⟨A,B,U,hb,ht⟩ := h₀
  have h₁ := (hp.losing e.side).1
  rw [ht,losing_orient] at h₁
  obtain ⟨hi,hn⟩ := List.nodup_cons.mp (List.nodup_append.mp h₁).2.1
  have h₂ := (same h hs ht hb).1
  have h₃ := order_pay (z:=undo (e::l) z) h hp (by rwa [cancel h]) hs ht hb
  rw [cancel h] at h₃
  refine ⟨U++[e.loser],⟨A,B,ht⟩,hi,hn,by simp,
    fun _ hm ↦ uniform_width hw (fun _ hx ↦ (h₂ _ hx).1) hm,?_,
    fun m hm ↦ peak h₃ (height_nn hz _) hm⟩
  intro m hm
  have hh := untouched (z:=undo (e::l) z) h hp (m:=m)
    (fun _ hh he ↦ hm (he ▸ (h₂ _ hh).2))
  rwa [cancel h] at hh

end Wren

end Bay


end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
