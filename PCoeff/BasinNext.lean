module

public import PCoeff.BasinLimit

/-! # A height cap controls the whole suspension vector at every positive chart -/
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


open Prism.Hinge.Strand.Cord

theorem some_after (hp : p.Valid) (hh : 0 < height p z i) :
    (∃ j, After p.top i j) ∨ (∃ j, After p.bottom i j) := by
  obtain ⟨U,V,he⟩ := List.append_of_mem (hp.2.2 i).1
  have hn := hp.1
  rw [he] at hn
  cases V with
  | cons m V => exact .inl ⟨m,by rw [he]; exact nextOf hn⟩
  | nil =>
    obtain ⟨A,B,hb⟩ := List.append_of_mem (hp.2.2 i).2
    have hm := hp.2.1
    rw [hb] at hm
    cases B with
    | cons m B => exact .inr ⟨m,by rw [hb]; exact nextOf hm⟩
    | nil =>
      have h : spanLen p.top z = spanLen p.bottom z := by
        rw [spanLen_full hp.1 (fun m ↦ (hp.2.2 m).1),spanLen_full hp.2.1 (fun m ↦ (hp.2.2 m).2)]
      rw [he,hb,spanLen_append,spanLen_append] at h
      rw [height_eq,Suspend.up,dn,he,hb,suffix_position hn,suffix_position hm] at hh
      linarith

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed
